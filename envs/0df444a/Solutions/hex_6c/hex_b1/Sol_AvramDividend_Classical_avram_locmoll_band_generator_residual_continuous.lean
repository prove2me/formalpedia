-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_generator_residual_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T09:05:12.694066+00:00
-- url     : https://prove2.me/submissions/ee73e8b2-7005-42aa-9b4b-c68329c656d7

import Mathlib
import Theorems.hex_00.hex_41.Thm_AvramDividend_Classical_continuousWithinAt_integral_of_integrable_uniform_bound
import Theorems.hex_a3.hex_25.Thm_AvramDividend_Classical_avram_locmoll_band_generator_uniform_envelope
import Theorems.hex_d1.hex_49.Thm_AvramDividend_Classical_generator_residual_continuousOn_compact_of_C2_jump_continuity
import Theorems.hex_93.hex_c5.Thm_AvramDividend_Classical_generatorIntegrand_continuousAt_of_continuous
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (l u : ℝ) (hl : 0 < l) (hlu : l < u)
    (q : ℝ) :
    ContinuousOn (fun x : ℝ => X.generator g x - q * g x) (Icc l u) := by 
  let μ : Measure ℝ := X.ν.restrict (Iio 0)
  obtain ⟨K,hK,hKb⟩ := avram_locmoll_band_generator_uniform_envelope X g hg hZero l u hl hlu
  have hmin_meas : AEStronglyMeasurable (fun y : ℝ => min 1 (y^2)) X.ν := by fun_prop
  have hmin_nonneg : 0 ≤ᵐ[X.ν] (fun y : ℝ => min 1 (y^2)) := by filter_upwards with y; positivity
  have hmin_full : Integrable (fun y : ℝ => min 1 (y^2)) X.ν :=
    (lintegral_ofReal_ne_top_iff_integrable hmin_meas hmin_nonneg).mp (ne_of_lt X.ν_integrable)
  have hbound_int : Integrable (fun y : ℝ => K * min 1 (y^2)) μ :=
    (hmin_full.mono_measure Measure.restrict_le_self).const_mul K
  have hmeas : ∀ x ∈ Icc l u, AEStronglyMeasurable (SpectrallyNegativeLevy.generatorIntegrand g x) μ := by
    intro x hx
    have hshift : Measurable (fun y : ℝ => g (x+y)) := hg.continuous.measurable.comp (measurable_const.add (measurable_id : Measurable (id : ℝ → ℝ)))
    have hind : Measurable (fun y : ℝ => (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y) :=
      measurable_const.indicator measurableSet_Ioo
    unfold SpectrallyNegativeLevy.generatorIntegrand
    exact ((hshift.sub measurable_const).sub ((measurable_const.mul measurable_id).mul hind)).aestronglyMeasurable
  have hbound : ∀ x ∈ Icc l u, ∀ᵐ y ∂μ, ‖SpectrallyNegativeLevy.generatorIntegrand g x y‖ ≤ K * min 1 (y^2) := by
    intro x hx
    filter_upwards [MeasureTheory.self_mem_ae_restrict (μ := X.ν) measurableSet_Iio] with y hy
    exact hKb x hx y hy
  apply generator_residual_continuousOn_compact_of_C2_jump_continuity X q g (u+1) l u hl hlu (by linarith) hg.contDiffOn
  intro x hx
  apply continuousWithinAt_integral_of_integrable_uniform_bound μ (Icc l u)
    (fun z y => SpectrallyNegativeLevy.generatorIntegrand g z y)
    (fun y => K * min 1 (y^2)) x hx hmeas hbound hbound_int
  filter_upwards [] with y
  exact (generatorIntegrand_continuousAt_of_continuous g x y hg.continuous.continuousAt
    hg.continuous.continuousAt (hg.continuous_deriv (by norm_num)).continuousAt).continuousWithinAt
