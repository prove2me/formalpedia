-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.nnrealSumNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:44:28.934367+00:00
-- url     : https://prove2.me/submissions/33caa4d3-d8ca-4241-befd-afb9b25a6d25

import Mathlib
set_option autoImplicit false
theorem solution
    (s : Finset Nat) (f : Nat → NNReal) :
    0 ≤ ∑ i ∈ s, f i := by
  positivity
