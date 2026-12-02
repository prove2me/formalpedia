-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.sumRangeTwoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:52:53.305053+00:00
-- url     : https://prove2.me/submissions/7ab4aa38-29a6-4076-8bac-74e7275ca83a

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) : ∑ i ∈ Finset.range 2, f i = f 0 + f 1 := by
  simp [Finset.sum_range_succ]
