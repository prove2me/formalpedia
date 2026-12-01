-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.markSumRangeOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:32:32.563713+00:00
-- url     : https://prove2.me/submissions/3e90a471-a7cf-46dc-a687-9cba10a8b869

import Mathlib
set_option autoImplicit false
theorem solution (M : Nat → Real) :
    ∑ i ∈ Finset.range 1, M i = M 0 := by
  simp
