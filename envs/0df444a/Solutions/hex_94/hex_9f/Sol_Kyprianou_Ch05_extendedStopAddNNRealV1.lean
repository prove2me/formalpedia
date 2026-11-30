-- Prove2me | solution 1 for Kyprianou.Ch05.extendedStopAddNNRealV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:32:16.843737+00:00
-- url     : https://prove2.me/submissions/81c3e2f5-3682-4371-9449-671eefb43ecd

import Mathlib.Probability.Process.Stopping
import Mathlib.Data.ENNReal.Operations
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Adding a deterministic nonnegative delay to an extended nonnegative stopping time preserves the stopping-time property. Its finite sublevels are either empty or earlier sublevels of the original stopping time. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (a : ℝ≥0) :
    IsStoppingTime F (fun w => τ w + (a : WithTop ℝ≥0)) := by
  intro t
  by_cases h : a ≤ t
  · have he : {w | τ w + (a : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
        {w | τ w ≤ ((t - a : ℝ≥0) : WithTop ℝ≥0)} := by
      ext w
      let v : ℝ≥0∞ := τ w
      change v + (a : ℝ≥0∞) ≤ (t : ℝ≥0∞) ↔
        v ≤ ((t - a : ℝ≥0) : ℝ≥0∞)
      have heq : (t : ℝ≥0∞) = ((t - a : ℝ≥0) : ℝ≥0∞) + (a : ℝ≥0∞) := by
        rw [← ENNReal.coe_add, tsub_add_cancel_of_le h]
      rw [heq]
      exact ENNReal.add_le_add_iff_right ENNReal.coe_ne_top
    rw [he]
    exact F.mono tsub_le_self _ (hτ (t - a))
  · have he : {w | τ w + (a : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext w
      constructor
      · intro hw
        let v : ℝ≥0∞ := τ w
        have hw' : v + (a : ℝ≥0∞) ≤ (t : ℝ≥0∞) := hw
        have ha : (a : ℝ≥0∞) ≤ v + (a : ℝ≥0∞) := le_add_self
        exact (h (ENNReal.coe_le_coe.mp (ha.trans hw'))).elim
      · exact False.elim
    rw [he]
    exact @MeasurableSet.empty Ω (F t)

