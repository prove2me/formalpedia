-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.upper_cutoff_finite_integral_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:48:32.969866+00:00
-- url     : https://prove2.me/submissions/24a37696-c01e-4e15-b8fd-cc6e44570c13

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem solution (F : ℝ → ℝ≥0∞) (hF : Measurable F) (ε : ℝ) (hε : 0 < ε)
    (hI : (∫⁻ s in Ioc (0 : ℝ) ε, F s ∂volume) < ⊤) :
    Tendsto (fun a : ℝ => ∫⁻ s in Ioc (0 : ℝ) a, F s ∂volume) (nhds 0) (nhds 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 ε)
  let g := fun a : ℝ => (Ioc (0 : ℝ) a).indicator F
  have hC : Tendsto (fun a : ℝ => ∫⁻ s, g a s ∂μ) (nhds 0)
      (nhds (∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence F
    · exact Eventually.of_forall fun a => hF.indicator measurableSet_Ioc
    · exact Eventually.of_forall fun a => Eventually.of_forall fun s =>
        indicator_le_self' (fun _ _ => zero_le) _
    · exact hI.ne
    · refine Eventually.of_forall fun s => ?_
      by_cases hs : 0 < s
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Iio_mem_nhds hs] with a ha
        exact (indicator_of_notMem (fun h : s ∈ Ioc (0 : ℝ) a => (not_le_of_gt ha) h.2) F).symm
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun a => ?_)
        exact (indicator_of_notMem (fun h : s ∈ Ioc (0 : ℝ) a => hs h.1) F).symm
  rw [lintegral_zero] at hC
  refine hC.congr' ?_
  filter_upwards [Iio_mem_nhds hε] with a ha
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right ha.le)]
