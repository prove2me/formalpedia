-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.discountedClock_right_limit_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:34:24.398056+00:00
-- url     : https://prove2.me/submissions/389815ba-6f8d-4da3-a302-eecf8aa89d0e

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Theorems.hex_dc.hex_6b.Thm_Kyprianou_Ch08_StageB_source_result81_measurable_ruin_path_reward

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (T : Ω → ℝ≥0∞) (hT : AEMeasurable T P) :
    Tendsto (fun q : ℝ => ∫ w, discountedAt q (T w) ∂P)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ w, discountedAt 0 (T w) ∂P)) := by
  have hq : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), 0 < q := self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · filter_upwards [hq] with q hq'
    have hm := (Kyprianou.Ch08.StageB.source_result81_measurable_ruin_path_reward q 0 hq'.le).1
    exact (hm.comp_aemeasurable hT).aestronglyMeasurable
  · filter_upwards [hq] with q hq'
    exact ae_of_all P fun w => by
      have h := (Kyprianou.Ch08.StageB.source_result81_measurable_ruin_path_reward q 0 hq'.le).2.1 (T w)
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  · exact integrable_const 1
  · exact ae_of_all P fun w => by
      by_cases ht : T w = (⊤ : WithTop ℝ≥0)
      · rw [ht]
        simp only [discountedAt]
        exact tendsto_const_nhds
      · obtain ⟨t,ht'⟩ := WithTop.ne_top_iff_exists.mp ht
        rw [← ht']
        simp only [discountedAt]
        have hc : Continuous (fun q : ℝ => Real.exp (-q * (t : ℝ))) :=
          Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
