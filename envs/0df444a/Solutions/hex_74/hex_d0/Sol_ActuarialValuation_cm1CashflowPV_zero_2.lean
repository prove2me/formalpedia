-- Prove2me | solution 2 for ActuarialValuation.cm1CashflowPV_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:39.670083+00:00
-- url     : https://prove2.me/submissions/8c7b822a-d2d9-4b55-ab78-8c5f16658bda

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_1c.hex_c1.Def_actuarial_cm1CashflowPV
open ActuarialValuation
theorem solution (c : ℕ → ℝ) (i : ℝ) : cm1CashflowPV c 0 i = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cm1CashflowPV; first | rfl | simp_all | ring | omega | grind | aesop)
