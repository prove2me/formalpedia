-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.discountProdSuccEq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:34:53.366072+00:00
-- url     : https://prove2.me/submissions/ef1c11d1-f212-4fd7-aa4d-a681667b354d

import Mathlib
set_option autoImplicit false
theorem solution (f : Nat → Real) (n : Nat) :
    ∏ i ∈ Finset.range (n + 1), f i =
    (∏ i ∈ Finset.range n, f i) * f n := by
  rw [Finset.prod_range_succ]
