-- Prove2me | solution 2 for ActuarialValuation.frDueValue_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:55.842367+00:00
-- url     : https://prove2.me/submissions/a36d9fbe-8d2f-4022-a0e8-96151c795aa7

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_4b.hex_09.Def_actuarial_frDueValue
open ActuarialValuation
theorem solution (c : ℕ → ℝ) (discount : ℝ → ℝ) (p q : ℕ → ℝ) (m : ℕ) : frDueValue c discount p q 0 m = 0 := by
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
  | (try unfold frDueValue; try unfold discount; first | rfl | simp_all | ring | omega | grind | aesop)
