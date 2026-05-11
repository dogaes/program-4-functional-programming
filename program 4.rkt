#lang racket

;; section 1: data structures

;; packet: id payload port ssecurity-level history
(struct packet (id payload port security-level history) #:transparent)

;; result types: success wraps a value, failure wraps a reason symbol
(struct success (val)    #:transparent)
(struct failure (reason) #:transparent)

;; StatefulResult: (cons Result log)
;; where Log is a list of symbols representing visited nodes

;; convenience constructors for StatefulResult
;; make-stateful-result: Result Log -> StatefulResult
(define (make-stateful-result result log)
  (cons result log))

;; stateful-result-result: StatefulResult -> Result
(define (stateful-result-result sr) (car sr))

;; stateful-result-log: StatefulResult -> Log
(define (stateful-result-log sr) (cdr sr))

;; section 2: the monadic chain function

;; chain-state: StatefulResult -> (Packet -> Result) -> Symbol -> StatefulResult
;; this is the core monadic binder. it threads state (the log) through the network
;;   while short-circuiting on failure (eihter monad behavior)
;; if the current result is a failure, the node function is NEVER called
;; the failure is passed along unchanged, but the node symbol is appended
;;   to the log (so we can see chain calls in the audit trail if desired)
;; if the current result is a success, the packet is unwrapped and passed
;; to the node function. the node's result is paired with the updated log

;;
(define (chain-state sr node-fn node-name)
  (let ([current-result (stateful-result-result sr)]
        [current-log (stateful-result-log sr)])
    (cond
      ;; short circuit: already failed-pass failure along, log the skipped node
      [(failure? current-result)
       (make-stateful-result current-result current-log)]

      ;; success: unwrap the packet and apply the node function
      [(success? current-result)
       (let* ([pkt        (success-val current-result)]
              [new-result (node-fn pkt)]
              [new-log    (append current-log (list node-name))])
         (make-stateful-result new-result new-log))])))


;; section 3: network node functions

;; firewall: packet -> result
;; only allows traffic on port 80 or port 443
(define (firewall p)
  (if (member (packet-port p) '(80 443))
      (success p)
      (failure 'firewall-blocked)))

;; vpn: packet -> result
;; prepends "ENC-" to payload and increments security-level by 1
(define (vpn p)
  (success
   (packet (packet-id p)
           (string-append "ENC-" (packet-payload p))
           (packet-port p)
           (+ 1 (packet-security-level p))
           (packet-history p))))

;; vault: packet -> result
;; adds 'vault to the beginning of history and increments security-level by 1
(define (vault p)
  (success
   (packet (packet-id p)
           (packet-payload p)
           (packet-port p)
           (+ 1 (packet-security-level p))
           (cons 'vault (packet-history p)))))

;; proxy: packet -> result
;; zero-trust rule: fails if 'vault appears in packet history
(define (proxy p)
  (if (member 'vault (packet-history p))
      (failure 'zero-trust-violation)
      (success
       (packet (packet-id p)
               (packet-payload p)
               (packet-port p)
               (packet-security-level p)
               (append (packet-history p) (list 'proxy))))))

;; terminal: packet -> result
;; requires security-level >= 2
(define (terminal p)
  (if (>= (packet-security-level p) 2)
      (success p)
      (failure 'insuffucuent-clearance)))

;; section 4: path traversal

;; traverse: packet -> (listof (cons Symbol NodeFn)) - StatefulResult
;; runs a packet through a sequence of nodes using foldl and chain-state
;; each element of the path is a (cons symbol function) pair
;; traverse: packet (listof (symbol . (packet->result))) -> StatefulResult
(define (traverse initial-packet path)
  (foldl
   (lambda (node-entry sr)
     (chain-state sr(cdr node-entry) (car node-entry)))
   (make-stateful-result (success initial-packet) '(home))
   path))

;; section 5: test scenarios

(define (display-scenario label sr)
  (displayln (string-append "---" label "---"))
  (display " Result: ") (displayln (stateful-result-result sr))
  (display " Log   : ") (displayln (stateful-result-log sr))
  (newline))

;; scenario A: the perfect run
;; path: home -> vpn -> vault -> terminal
;; expected: success, security-level = 2

(define scenario-a-packet (packet 1 "data" 443 0 '()))
(define scenario-a-path
  (list (cons 'vpn      vpn)
        (cons 'vault    vault)
        (cons 'terminal terminal)))

(define scenario-a-result (traverse scenario-a-packet scenario-a-path))

;; scenario b: the zero-trust breach
;; path: home -> vault -> proxy
;; expected: (failure 'zero-trust-violation)

(define scenario-b-packet (packet 2 "secret" 80 0 '()))
(define scenario-b-path
  (list (cons 'vault vault)
        (cons 'proxy proxy)))

(define scenario-b-result (traverse scenario-b-packet scenario-b-path))

  
;; scenario c: the short circuit
;; path: home -> firewall (fail on port 21) -> vpn -> vault
;; expected: (failure 'firewall-blocked)
;; verification: vpn and vault are never called

(define vpn-called?   #f)
(define vault-called? #f)

;; instrumented wrappers to detect if they are ever invoked
(define (vpn-instrumented p)
  (set! vpn-called? #t)
  (vpn p))

(define (vault-instrumented p)
  (set! vault-called? #t)
  (vault p))

(define scenario-c-packet (packet 3 "data" 21 0 '()))
(define scenario-c-path
  (list (cons 'firewall firewall)
        (cons 'vpn      vpn-instrumented)
        (cons 'vault    vault-instrumented)))

(define scenario-c-result (traverse scenario-c-packet scenario-c-path))


;; scenario d: the quasi-onion router
;; path: home -> firewall -> proxy -> vpn -> prox -> vault -> vpn -> firewall -> terminal
;; rules satisfied:
;; -starts with a firewall
;; -two proxies before the vault (neither fails because vault not yet visited)
;; -vpn before the second proxy (port 443 allows firewall through)
;; -vpn again after vault but before terminal
;; -ends at terminal
(define scenario-d-packet (packet 4 "onion" 443 0 '()))
(define scenario-d-path
  (list (cons 'firewall firewall) ; passes port 443
        (cons 'proxy    proxy) ; proxy #1 - no vault yet, OK
        (cons 'vpn      vpn) ; encrypt + security++
        (cons 'proxy    proxy) ; proxy #2 -still no vault, OK
        (cons 'vault    vault) ; enter vault: history gets 'vault, security++
        (cons 'vpn      vpn) ; encrypt again after vault
        (cons 'firewall firewall) ; extra fireall for flavor
        (cons 'terminal terminal))) ; security-level should be >= 2

(define scenario-d-result (traverse scenario-d-packet scenario-d-path))


;; section d: output

(displayln "===============================")
(displayln " CS 353 - Zero-Trust Network Auditor")
(displayln "===============================")
(newline)

(display-scenario " Scenario A: The Perfect Run " scenario-a-result)
(display-scenario " Scenario B: The Zero-Trust Breach " scenario-b-result)
(display-scenario " Scenario C: The Short-Circuit " scenario-c-result)

;; scenario c verification
(display " VPN   called? ") (displayln vpn-called?)
(display " Vault called? ") (displayln vault-called?)
(newline)

(display-scenario " Scenario D: The Quasi-Onion Router " scenario-d-result)
  
               








  