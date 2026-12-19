-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra0
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:36:39.268452+00:00
-- url     : https://prove2.me/submissions/251ee509-229d-4ea8-b9dc-853a7de1b285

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
    (hq1 : 0 ≤ (57200 / 7531 : ℝ) * a + (1250 / 443 : ℝ) * b + (-475 / 443 : ℝ) * m + (-18035 / 7531 : ℝ))
    (hq2 : 0 ≤ (-149450 / 22593 : ℝ) * a + (-1250 / 443 : ℝ) * b + (12500 / 1329 : ℝ) * m + (-67720 / 22593 : ℝ))
    (hq3 : 0 ≤ (250 / 17 : ℝ) * a + (-25 / 3 : ℝ) * m + (2 / 17 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (650 / 51 : ℝ) * a + (-25 / 3 : ℝ) * m + (46 / 51 : ℝ), (-193750 / 22593 : ℝ) * a + (-1250 / 443 : ℝ) * b + (12500 / 1329 : ℝ) * m + (-50000 / 22593 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (127300 / 22593 : ℝ) * a + (1250 / 443 : ℝ) * b + (-475 / 443 : ℝ) * m + (-36385 / 22593 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
