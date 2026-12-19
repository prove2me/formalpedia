-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra7
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:41:09.993039+00:00
-- url     : https://prove2.me/submissions/d00c7b01-a650-40e4-8a16-0ffbf8a8298d

import Definitions.hex_81.hex_41.Def_HlawkaDiagonal_v1_MainGeometryFinal_LowCell13_Vertices
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13

attribute [local simp] Matrix.cons_val_two

set_option maxHeartbeats 0 in
theorem solution (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ))
    (hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ))
    (hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (-8050 / 809 : ℝ) * a + (23750 / 10517 : ℝ) * b + (40 / 13 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (92775 / 10517 : ℝ) * a + (-11875 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ), (-28750 / 10517 : ℝ) * a + (28750 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
