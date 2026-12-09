-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.translateDensityWindow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:19.784301+00:00
-- url     : https://prove2.me/submissions/81007e8d-c378-4d42-b034-71a7326d9fa9

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Set
open scoped ENNReal

theorem solution (a d : ℝ) (hd : 0 ≤ d)
    (g : ℝ → ℝ≥0∞) :
    (∫⁻ y in Icc (0:ℝ) (a+d), (if 0 ≤ y-d then g (y-d) else 0)) =
    ∫⁻ y in Icc (0:ℝ) a, g y := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  let f := (Icc (0:ℝ) a).indicator g
  have he (y : ℝ) : (Icc 0 (a+d)).indicator (fun z => if 0 ≤ z-d then g (z-d) else 0) y =
      f (y + -d) := by
    have H (h : 0 ≤ y-d ∧ y-d ≤ a) : y ∈ Icc 0 (a+d) := ⟨by linarith [h.1],by linarith [h.2]⟩
    rw [← sub_eq_add_neg]
    by_cases h : y-d ∈ Icc (0:ℝ) a
    · have h' := H h
      rw [Set.indicator_of_mem h', if_pos h.1]
      exact (Set.indicator_of_mem h g).symm
    · rw [show f (y-d) = 0 from Set.indicator_of_notMem h g]
      by_cases h' : y ∈ Icc (0:ℝ) (a+d)
      · rw [Set.indicator_of_mem h']
        exact if_neg (fun hl => h ⟨hl,by linarith [h'.2]⟩)
      · exact Set.indicator_of_notMem h' _
  simp_rw [he]
  exact lintegral_add_right_eq_self (μ := volume) f (-d)
