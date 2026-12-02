-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.cardRangeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:38:16.450279+00:00
-- url     : https://prove2.me/submissions/e5a21096-03c1-414a-897b-22a565257fc8

import Mathlib
set_option autoImplicit false
theorem solution
    (n : Nat) : (Finset.range n).card = n := by
  exact Finset.card_range n
