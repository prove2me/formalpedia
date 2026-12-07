-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_band_population_supplies_clipped_positive_weight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:53:25.146423+00:00
-- url     : https://prove2.me/submissions/460688cb-4931-4d36-888c-6616e45d3938

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    (Y : Time → Mass) (hY : Measurable Y) (d D : Time)
    (hd : 0 < d) (hdD : d ≤ D) :
    ∃ w : ℝ → ℝ≥0, Measurable w ∧
      (∀ a b : ℝ, IntervalIntegrable (fun r => (w r : ℝ)) volume a b) ∧
      (∀ r, d ≤ w r ∧ w r ≤ D) ∧
      (∀ r, (d : Mass) ≤ Y r.toNNReal → Y r.toNNReal ≤ D → (w r : Mass) = Y r.toNNReal) := by
  let w (r : ℝ) := min D (max d (Y r.toNNReal).toNNReal)
  have hw : Measurable w :=
    measurable_const.min (measurable_const.max
      (ENNReal.measurable_toNNReal.comp (hY.comp measurable_real_toNNReal)))
  have hB (r : ℝ) : d ≤ w r ∧ w r ≤ D :=
    ⟨le_min hdD (le_max_left _ _), min_le_left _ _⟩
  refine ⟨w,hw,?_,hB,?_⟩
  · intro a b
    apply IntegrableOn.intervalIntegrable
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIcc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
    exact Integrable.of_bound (NNReal.continuous_coe.measurable.comp hw).aestronglyMeasurable (D : ℝ)
      (Filter.Eventually.of_forall fun r => by
        simpa [Real.norm_eq_abs,abs_of_nonneg NNReal.zero_le_coe] using
          (NNReal.coe_le_coe.mpr (hB r).2 : (w r : ℝ) ≤ D))
  · intro r hr hr'
    have hfin : Y r.toNNReal ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hr'
    have hcast : ((Y r.toNNReal).toNNReal : Mass) = Y r.toNNReal := ENNReal.coe_toNNReal hfin
    have hl : d ≤ (Y r.toNNReal).toNNReal := ENNReal.coe_le_coe.mp (hcast ▸ hr)
    have hu : (Y r.toNNReal).toNNReal ≤ D := ENNReal.coe_le_coe.mp (hcast ▸ hr')
    simpa only [w,max_eq_right hl,min_eq_right hu] using hcast
