-- Prove2me | solution 4 for Kyprianou.Ch06.WorkerC.nnrealSumNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.78529+00:00
-- url     : https://prove2.me/submissions/b3df8307-e8c6-41d7-8653-a47869d7dbed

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
