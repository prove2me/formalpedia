-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave5_03b_actual_full_negative_C2_source_generator_drift_uniform_ENorm_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-01T11:22:09.767829+00:00
-- url     : https://prove2.me/submissions/83a42839-1a5f-409b-8c59-39d83a0ed7c2

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_5e.hex_ef.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_full_negative_C2_source_taylor_L1_envelope
import Theorems.hex_5e.hex_3b.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_source_generator_jump_drift_integral_eq

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- Uniform finite ENorm bound on the original stopped nonlinear negative
jump generator drift at every prepayment time and sample, from actual ν. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let JG : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) *
      (if Y p.1 ∈ Icc (u + δ) v then
        SpectrallyNegativeLevy.generatorIntegrand w (Y p.1) p.2 else 0)
    ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ p : ℝ≥0 × Ω,
        ‖∫ z in Iio (0 : ℝ), JG (p,z) ∂X.ν‖ₑ ≤ K := by
  let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
    (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
  let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
    (if Y p.1 ∈ Icc (u + δ) v then
      w (Y p.1 + p.2) - w (Y p.1) else 0) -
    (if -1 < p.2 then
      p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
      else 0)
  let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
    (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * H p
  let JG : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
    (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) *
    (if Y p.1 ∈ Icc (u + δ) v then
      SpectrallyNegativeLevy.generatorIntegrand w (Y p.1) p.2 else 0)
  change ∃ K : ℝ≥0∞, K < ⊤ ∧
    ∀ p : ℝ≥0 × Ω,
      ‖∫ z in Iio (0 : ℝ), JG (p,z) ∂X.ν‖ₑ ≤ K
  obtain ⟨M, hM, hglobal⟩ :=
    avram_wave5_03b_actual_ruin_stopped_full_negative_C2_source_taylor_L1_envelope
      X x D hD w C u v δ hw hw_cont hw_neg hu hδ hδone huv hv
  have hmin_meas : AEStronglyMeasurable
      (fun z : ℝ => min 1 (z ^ 2)) X.ν := by fun_prop
  have hmin_nonneg : 0 ≤ᵐ[X.ν] (fun z : ℝ => min 1 (z ^ 2)) := by
    filter_upwards with z
    positivity
  have hmin_full : Integrable (fun z : ℝ => min 1 (z ^ 2)) X.ν :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hmin_meas hmin_nonneg).mp (ne_of_lt X.ν_integrable)
  have hmin : Integrable (fun z : ℝ => min 1 (z ^ 2))
      (X.ν.restrict (Iio (0 : ℝ))) :=
    hmin_full.mono_measure Measure.restrict_le_self
  have hcontrol : Integrable (fun z : ℝ => M * min 1 (z ^ 2))
      (X.ν.restrict (Iio (0 : ℝ))) :=
    hmin.const_mul M
  have hcontrol_meas : AEStronglyMeasurable
      (fun z : ℝ => M * min 1 (z ^ 2))
      (X.ν.restrict (Iio (0 : ℝ))) := by fun_prop
  have hcontrol_nonneg : 0 ≤ᵐ[X.ν.restrict (Iio (0 : ℝ))]
      (fun z : ℝ => M * min 1 (z ^ 2)) := by
    filter_upwards with z
    positivity
  let K : ℝ≥0∞ :=
    ∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (M * min 1 (z ^ 2)) ∂X.ν
  have hKne : K ≠ ⊤ :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hcontrol_meas hcontrol_nonneg).mpr hcontrol
  have hKfin : K < ⊤ := lt_top_iff_ne_top.mpr hKne
  refine ⟨K, hKfin, ?_⟩
  intro p
  have heq :
      (∫ z in Iio (0 : ℝ), HS (p,z) ∂X.ν) =
      (∫ z in Iio (0 : ℝ), JG (p,z) ∂X.ν) := by
    simpa [HS, H, JG, Y] using
      (avram_wave5_03b_actual_ruin_stopped_source_generator_jump_drift_integral_eq
        X x D hD w u v δ p (Iio (0 : ℝ))
        measurableSet_Iio (Subset.rfl))
  have hdom : (∫⁻ z in Iio (0 : ℝ),
      ENNReal.ofReal (|HS (p,z)|) ∂X.ν) ≤ K := by
    apply lintegral_mono_ae
    filter_upwards [MeasureTheory.self_mem_ae_restrict
      (μ := X.ν) measurableSet_Iio] with z hz
    exact ENNReal.ofReal_le_ofReal (hglobal p z hz)
  calc
    ‖∫ z in Iio (0 : ℝ), JG (p,z) ∂X.ν‖ₑ =
        ‖∫ z in Iio (0 : ℝ), HS (p,z) ∂X.ν‖ₑ :=
      congrArg (fun r : ℝ => ‖r‖ₑ) heq.symm
    _ ≤ ∫⁻ z in Iio (0 : ℝ),
        ENNReal.ofReal (|HS (p,z)|) ∂X.ν := by
      simpa only [Real.enorm_eq_ofReal_abs] using
        (enorm_integral_le_lintegral_enorm
          (μ := X.ν.restrict (Iio (0 : ℝ))) (fun z : ℝ => HS (p,z)))
    _ ≤ K := hdom
