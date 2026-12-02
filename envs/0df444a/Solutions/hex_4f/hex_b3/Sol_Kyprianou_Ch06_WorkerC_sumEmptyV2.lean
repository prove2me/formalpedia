-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.sumEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:02:57.976187+00:00
-- url     : https://prove2.me/submissions/6c1e15c6-9aff-44aa-a0ce-cadc9a168cba

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) : ∑ i ∈ Finset.range 0, f i = 0 := by
  simp
