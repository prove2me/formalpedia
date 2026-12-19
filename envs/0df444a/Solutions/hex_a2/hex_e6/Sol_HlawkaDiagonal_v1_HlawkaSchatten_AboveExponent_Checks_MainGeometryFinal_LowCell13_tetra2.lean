-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra2
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:37:56.208262+00:00
-- url     : https://prove2.me/submissions/04e9a8f0-4e20-4aca-aa44-56bc8dadf423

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
    (hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ))
    (hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ))
    (hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ))
    (hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (198 / 17 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3448 / 1105 : ℝ), (-5822 / 663 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (15724 / 3315 : ℝ), (4600 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3013 / 663 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
