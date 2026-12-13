-- Prove2me | solution 1 for HlibiciucLeahu2026.prop_5_2_global
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T18:11:36.666373+00:00
-- url     : https://prove2.me/submissions/b756a711-cc99-42d7-b254-3ebe9944fc2c

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (D Dh ε : ℝ) (hD : 0 ≤ D) (h : |Dh - D| ≤ 4 * ε) :
    |Real.sqrt (max Dh 0) / 2 - Real.sqrt D / 2| ≤ Real.sqrt ε := by
  let E := max Dh 0
  have hE : 0 ≤ E := le_max_right _ _
  have he : |E-D| ≤ 4*ε := by
    by_cases hp : 0 ≤ Dh
    · simpa [E, max_eq_left hp] using h
    · have hneg : Dh ≤ 0 := le_of_not_ge hp
      simp [E, max_eq_right hneg, abs_of_nonpos (neg_nonpos.mpr hD)]
      linarith only [(abs_le.mp h).1, hneg]
  let a := Real.sqrt E
  let b := Real.sqrt D
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hSa : a^2 = E := Real.sq_sqrt hE
  have hSb : b^2 = D := Real.sq_sqrt hD
  have hs : (a-b)^2 ≤ |E-D| := by
    rcases le_total b a with hab | hab
    · have hED : D ≤ E := by nlinarith only [hSa,hSb,mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha hb)]
      rw [abs_of_nonneg (sub_nonneg.mpr hED)]
      nlinarith only [hSa,hSb,mul_nonneg (sub_nonneg.mpr hab) hb]
    · have hDE : E ≤ D := by nlinarith only [hSa,hSb,mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha hb)]
      rw [abs_of_nonpos (sub_nonpos.mpr hDE)]
      nlinarith only [hSa,hSb,mul_nonneg (sub_nonneg.mpr hab) ha]
  apply Real.le_sqrt_of_sq_le
  change |a/2-b/2| ^ 2 ≤ ε
  rw [sq_abs]
  nlinarith only [hs.trans he]
