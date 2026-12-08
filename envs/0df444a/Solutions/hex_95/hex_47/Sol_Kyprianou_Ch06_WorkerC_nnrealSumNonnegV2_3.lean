-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC.nnrealSumNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:04:45.721343+00:00
-- url     : https://prove2.me/submissions/3920890e-48dc-4d8a-8e76-e370a2351421

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution
    (s : Finset Nat) (f : Nat → NNReal) :
    0 ≤ ∑ i ∈ s, f i := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
