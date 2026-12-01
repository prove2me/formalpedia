-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedSumRangeSuccTwoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:49:50.88678+00:00
-- url     : https://prove2.me/submissions/c88cc941-5153-4779-9349-ca9cc8cb6279

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) (n : Nat) :
    ∑ i ∈ Finset.range (n + 2), f i =
      ∑ i ∈ Finset.range n, f i + f n + f (n + 1) := by
  rw [show n + 2 = (n + 1) + 1 from rfl]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
