-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra4
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:39:13.93882+00:00
-- url     : https://prove2.me/submissions/d6e56989-ac7d-455c-8f2d-41ae4918a3cc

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
    (hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ))
    (hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ))
    (hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ))
    (hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-5333 / 4095 : ℝ) * m + (28166 / 11375 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1268 / 315 : ℝ) * m + (-2536 / 875 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (1657 / 585 : ℝ) * m + (-4189 / 1625 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
