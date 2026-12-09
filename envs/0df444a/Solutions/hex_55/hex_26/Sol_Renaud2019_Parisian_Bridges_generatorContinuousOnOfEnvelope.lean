-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.generatorContinuousOnOfEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:50:41.311078+00:00
-- url     : https://prove2.me/submissions/65716a2d-c79a-4449-bd8a-8e99efd00f93

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (g : ℝ → ℝ)
    (S : Set ℝ) (hg : Continuous g) (hd : ContinuousOn (deriv g) S)
    (hσ : ContinuousOn (fun y => L.σ^2/2*iteratedDeriv 2 g y) S)
    (M : ℝ → ℝ) (hM : IntegrableOn M (Iio (0:ℝ)) L.ν)
    (hB : ∀ y ∈ S, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand g y z‖ ≤ M z) :
    ContinuousOn (L.generator g) S := by
  let μ := L.ν.restrict (Iio (0:ℝ))
  have hm (y : ℝ) : AEStronglyMeasurable (SpectrallyNegativeLevy.generatorIntegrand g y) μ :=
    (((hg.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).sub
      ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo))).aestronglyMeasurable
  have H (y : ℝ) (hy : y ∈ S) :
      ContinuousWithinAt (fun y => ∫ z, SpectrallyNegativeLevy.generatorIntegrand g y z ∂μ) S y := by
    apply tendsto_integral_filter_of_dominated_convergence (μ := μ) M
    · exact Eventually.of_forall hm
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with z hz
      exact hB x hx z hz
    · exact hM
    · apply Eventually.of_forall
      intro z
      have hc : ContinuousWithinAt (fun x => g (x+z)) S y :=
        (hg.comp (continuous_id.add continuous_const)).continuousWithinAt
      exact ((hc.sub hg.continuousWithinAt).sub
        (((hd y hy).mul continuousWithinAt_const).mul continuousWithinAt_const)).tendsto
  have hc : ContinuousOn (fun y : ℝ => L.c*deriv g y) S := continuousOn_const.mul hd
  have H' := (hσ.add hc).add H
  exact H'
