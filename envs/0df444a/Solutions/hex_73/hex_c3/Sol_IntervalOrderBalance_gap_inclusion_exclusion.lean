-- Prove2me | solution 1 for IntervalOrderBalance.gap_inclusion_exclusion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:21:25.019007+00:00
-- url     : https://prove2.me/submissions/e6aa490e-db47-4ae1-bbe1-1df33f5a56b8

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (N1 N2 N3 cardA cardB cardU cardI : Nat)
    (hcov : N2 ≤ cardA + cardB)
    (hie : cardA + cardB = cardU + cardI)
    (hU : cardU ≤ N1)
    (hI : cardI ≤ N3) :
    N2 ≤ N1 + N3 := by
  omega
