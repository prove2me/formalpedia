-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_generator_convolution_upper_strip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:41:42.609664+00:00
-- url     : https://prove2.me/submissions/467d70b5-29bd-4915-9231-9e69963a115e

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib
import Theorems.hex_56.hex_18.Thm_AvramDividend_Classical_avram_locmoll_jump_fubini_core
import Theorems.hex_b1.hex_3c.Thm_AvramDividend_Classical_avram_locmoll_jump_shifted_agreement
import Theorems.hex_d7.hex_c9.Thm_AvramDividend_Classical_avram_locmoll_local_window_extension
import Theorems.hex_16.hex_a8.Thm_AvramDividend_Classical_avram_locmoll_translated_jet_transfer
import Theorems.hex_f6.hex_51.Thm_AvramDividend_Classical_avram_locmoll_weighted_jump_product
import Theorems.hex_a9.hex_27.Thm_AvramDividend_Classical_levy_negative_jump_measure_sFinite
open AvramDividend.Classical
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
private theorem unsigned_avram_locmoll_interior_jet_interchange
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ)
    (w V ρ : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (δ : ℝ) (hδ : 0 < δ)
    (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hVeq : ∀ y : ℝ, ENNReal.ofReal y ≤ C → V y = w y)
    (hVmono : Monotone V) (hVnonneg : ∀ y, 0 ≤ V y)
    (hVzero : ∀ y < 0, V y = 0)
    (hρI : Integrable ρ) (hρnorm : (∫ r, ρ r) = 1)
    (hρpos : 0 ≤ᵐ[volume] ρ)
    (hρsupport : ∀ᵐ r ∂volume, ρ r ≠ 0 →
      r ∈ Icc (δ / 3) (2 * (δ / 3)))
    (hρsmooth : ContDiff ℝ 2 ρ) (hρcompact : HasCompactSupport ρ)
    (hI : ∀ y : ℝ, Integrable (fun r => ρ r * V (y - r)))
    (hg : ContDiff ℝ 2 (fun y => ∫ r, ρ r * V (y - r)))
    (y : ℝ) (hy : δ ≤ y) (hyC : ENNReal.ofReal y ≤ C) :
    Integrable (fun r => ρ r * w (y - r)) ∧
    Integrable (fun r => ρ r * deriv w (y - r)) ∧
    Integrable (fun r => ρ r * iteratedDeriv 2 w (y - r)) ∧
    (∫ r, ρ r * V (y - r)) = (∫ r, ρ r * w (y - r)) ∧
    deriv (fun t => ∫ r, ρ r * V (t - r)) y = (∫ r, ρ r * deriv w (y - r)) ∧
    iteratedDeriv 2 (fun t => ∫ r, ρ r * V (t - r)) y =
      (∫ r, ρ r * iteratedDeriv 2 w (y - r)) := by 
  obtain ⟨F, hF, hFc, he⟩ := avram_locmoll_local_window_extension
    w V C δ y hδ hy hyC hw_smooth hVeq
  exact avram_locmoll_translated_jet_transfer w V F ρ δ y hδ hρI
    hρsupport hF hFc he

private theorem unsigned_avram_locmoll_actual_jump_product
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ)
    (w V ρ : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (δ : ℝ) (hδ : 0 < δ)
    (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hVeq : ∀ y : ℝ, ENNReal.ofReal y ≤ C → V y = w y)
    (hVmono : Monotone V) (hVnonneg : ∀ y, 0 ≤ V y)
    (hVzero : ∀ y < 0, V y = 0)
    (hρI : Integrable ρ) (hρnorm : (∫ r, ρ r) = 1)
    (hρpos : 0 ≤ᵐ[volume] ρ)
    (hρsupport : ∀ᵐ r ∂volume, ρ r ≠ 0 →
      r ∈ Icc (δ / 3) (2 * (δ / 3)))
    (hρsmooth : ContDiff ℝ 2 ρ) (hρcompact : HasCompactSupport ρ)
    (hI : ∀ y : ℝ, Integrable (fun r => ρ r * V (y - r)))
    (hg : ContDiff ℝ 2 (fun y => ∫ r, ρ r * V (y - r)))
    (y : ℝ) (hy : δ ≤ y) (hyC : ENNReal.ofReal y ≤ C)
    (hD1 : Integrable (fun r => ρ r * deriv w (y - r)))
    (hd1 : deriv (fun t => ∫ r, ρ r * V (t - r)) y =
      (∫ r, ρ r * deriv w (y - r))) :
    Integrable (fun p : ℝ × ℝ => ρ p.1 *
      SpectrallyNegativeLevy.generatorIntegrand w (y - p.1) p.2)
      (volume.prod (X.ν.restrict (Iio 0))) := by 
  let ν := X.ν.restrict (Iio 0)
  letI : SFinite ν := levy_negative_jump_measure_sFinite X
  obtain ⟨hVc, hd, hv, he⟩ := avram_locmoll_jump_shifted_agreement
    w V C δ y hδ hy hyC hw_smooth hVeq
  have hs : ∀ᵐ r ∂volume, ρ r ≠ 0 →
      y - r ∈ Icc (y - 2 * (δ / 3)) (y - δ / 3) := by
    filter_upwards [hρsupport] with r hr
    intro hne
    exact ⟨by linarith [(hr hne).2], by linarith [(hr hne).1]⟩
  have hP := avram_locmoll_weighted_jump_product X V ρ y
    (y - 2 * (δ / 3)) (y - δ / 3) (by linarith) (by linarith)
    (by linarith) hVmono hVnonneg hVc hρI hρsmooth.continuous.measurable hs
  apply hP.congr
  have hs' : ∀ᵐ p ∂volume.prod ν, ρ p.1 ≠ 0 →
      p.1 ∈ Icc (δ / 3) (2 * (δ / 3)) :=
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := ν)).tendsto_ae.eventually hρsupport
  have hz' : ∀ᵐ p : ℝ × ℝ ∂volume.prod ν, p.2 < 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := ν)).tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Iio)
  filter_upwards [hs', hz'] with p hp hz
  by_cases hzero : ρ p.1 = 0
  · simp [hzero]
  · rw [he p.1 (hp hzero) p.2 hz]

private theorem unsigned_avram_locmoll_actual_jump_pointwise
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ)
    (w V ρ : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (δ : ℝ) (hδ : 0 < δ)
    (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hVeq : ∀ y : ℝ, ENNReal.ofReal y ≤ C → V y = w y)
    (hVmono : Monotone V) (hVnonneg : ∀ y, 0 ≤ V y)
    (hVzero : ∀ y < 0, V y = 0)
    (hρI : Integrable ρ) (hρnorm : (∫ r, ρ r) = 1)
    (hρpos : 0 ≤ᵐ[volume] ρ)
    (hρsupport : ∀ᵐ r ∂volume, ρ r ≠ 0 →
      r ∈ Icc (δ / 3) (2 * (δ / 3)))
    (hρsmooth : ContDiff ℝ 2 ρ) (hρcompact : HasCompactSupport ρ)
    (hI : ∀ y : ℝ, Integrable (fun r => ρ r * V (y - r)))
    (hg : ContDiff ℝ 2 (fun y => ∫ r, ρ r * V (y - r)))
    (y : ℝ) (hy : δ ≤ y) (hyC : ENNReal.ofReal y ≤ C)
    (hD1 : Integrable (fun r => ρ r * deriv w (y - r)))
    (hd1 : deriv (fun t => ∫ r, ρ r * V (t - r)) y =
      (∫ r, ρ r * deriv w (y - r))) :
    ∀ z < 0, SpectrallyNegativeLevy.generatorIntegrand
      (fun t => ∫ r, ρ r * V (t - r)) y z =
      ∫ r, ρ r * SpectrallyNegativeLevy.generatorIntegrand w (y - r) z := by 
  intro z hz
  obtain ⟨hVc, hd, hv, he⟩ := avram_locmoll_jump_shifted_agreement
    w V C δ y hδ hy hyC hw_smooth hVeq
  let A : ℝ → ℝ := fun r => ρ r * V (y + z - r)
  let B : ℝ → ℝ := fun r => ρ r * V (y - r)
  let D : ℝ → ℝ := fun r => ρ r * deriv w (y - r)
  let c : ℝ := (Ioo (-1 : ℝ) 1).indicator 1 z
  have hA : Integrable A := hI (y + z)
  have hB : Integrable B := hI y
  have hD : Integrable D := hD1
  have hpoint : (fun r => A r - B r - D r * z * c) =ᵐ[volume]
      (fun r => ρ r * SpectrallyNegativeLevy.generatorIntegrand w (y - r) z) := by
    filter_upwards [hρsupport] with r hr
    by_cases hzero : ρ r = 0
    · simp [A, B, D, hzero]
    · have hval := hv r (hr hzero) z hz.le
      have hbase := hv r (hr hzero) 0 le_rfl
      have hbase' : V (y - r) = w (y - r) := by simpa using hbase
      simp only [A, B, D, c, hval, hbase', SpectrallyNegativeLevy.generatorIntegrand]
      rw [show y - r + z = y + z - r by ring]
      ring
  have hlin : (∫ r, A r - B r - D r * z * c) =
      (∫ r, A r) - (∫ r, B r) - (∫ r, D r) * z * c := by
    calc
      _ = (∫ r, A r - B r) - (∫ r, D r * z * c) :=
        integral_sub (hA.sub hB) ((hD.mul_const z).mul_const c)
      _ = _ := by rw [integral_sub hA hB, integral_mul_const, integral_mul_const]
  change (∫ r, A r) - (∫ r, B r) -
    deriv (fun t => ∫ r, ρ r * V (t - r)) y * z * c = _
  rw [hd1]
  change (∫ r, A r) - (∫ r, B r) - (∫ r, D r) * z * c =
    ∫ r, ρ r * SpectrallyNegativeLevy.generatorIntegrand w (y - r) z
  exact hlin.symm.trans (integral_congr_ae hpoint)

private theorem unsigned_avram_locmoll_jump_integral_interchange
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ)
    (w V ρ : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (δ : ℝ) (hδ : 0 < δ)
    (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hVeq : ∀ y : ℝ, ENNReal.ofReal y ≤ C → V y = w y)
    (hVmono : Monotone V) (hVnonneg : ∀ y, 0 ≤ V y)
    (hVzero : ∀ y < 0, V y = 0)
    (hρI : Integrable ρ) (hρnorm : (∫ r, ρ r) = 1)
    (hρpos : 0 ≤ᵐ[volume] ρ)
    (hρsupport : ∀ᵐ r ∂volume, ρ r ≠ 0 →
      r ∈ Icc (δ / 3) (2 * (δ / 3)))
    (hρsmooth : ContDiff ℝ 2 ρ) (hρcompact : HasCompactSupport ρ)
    (hI : ∀ y : ℝ, Integrable (fun r => ρ r * V (y - r)))
    (hg : ContDiff ℝ 2 (fun y => ∫ r, ρ r * V (y - r)))
    (y : ℝ) (hy : δ ≤ y) (hyC : ENNReal.ofReal y ≤ C)
    (hD1 : Integrable (fun r => ρ r * deriv w (y - r)))
    (hd1 : deriv (fun t => ∫ r, ρ r * V (t - r)) y =
      (∫ r, ρ r * deriv w (y - r))) :
    X.GeneratorIntegrable (fun t => ∫ r, ρ r * V (t - r)) y ∧
    Integrable (fun r => ρ r * (∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand w (y - r) z ∂X.ν)) ∧
    (∫ z in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand
      (fun t => ∫ r, ρ r * V (t - r)) y z ∂X.ν) =
    (∫ r, ρ r * (∫ z in Iio (0 : ℝ),
      SpectrallyNegativeLevy.generatorIntegrand w (y - r) z ∂X.ν)) := by 
  let ν := X.ν.restrict (Iio 0)
  letI : SFinite ν := levy_negative_jump_measure_sFinite X
  have hP := unsigned_avram_locmoll_actual_jump_product X q w V ρ C hC δ hδ
    hw_smooth hVeq hVmono hVnonneg hVzero hρI hρnorm
    hρpos hρsupport hρsmooth hρcompact hI hg y hy hyC hD1 hd1
  have he := unsigned_avram_locmoll_actual_jump_pointwise X q w V ρ C hC δ hδ
    hw_smooth hVeq hVmono hVnonneg hVzero hρI hρnorm
    hρpos hρsupport hρsmooth hρcompact hI hg y hy hyC hD1 hd1
  have he' : ∀ᵐ z ∂ν, SpectrallyNegativeLevy.generatorIntegrand
      (fun t => ∫ r, ρ r * V (t - r)) y z =
      ∫ r, ρ r * SpectrallyNegativeLevy.generatorIntegrand w (y - r) z :=
    ae_restrict_of_forall_mem measurableSet_Iio he
  exact avram_locmoll_jump_fubini_core ν ρ
    (fun r z => SpectrallyNegativeLevy.generatorIntegrand w (y - r) z)
    (SpectrallyNegativeLevy.generatorIntegrand
      (fun t => ∫ r, ρ r * V (t - r)) y) hP he'

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ)
    (w V ρ : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (δ : ℝ) (hδ : 0 < δ)
    (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (b K : ℝ) (hK : 0 ≤ K)
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.generator w y - q * w y ≤ if y ≤ b then 0 else K)
    (hVeq : ∀ y : ℝ, ENNReal.ofReal y ≤ C → V y = w y)
    (hVmono : Monotone V) (hVnonneg : ∀ y, 0 ≤ V y)
    (hVzero : ∀ y < 0, V y = 0)
    (hρI : Integrable ρ) (hρnorm : (∫ r, ρ r) = 1)
    (hρpos : 0 ≤ᵐ[volume] ρ)
    (hρsupport : ∀ᵐ r ∂volume, ρ r ≠ 0 →
      r ∈ Icc (δ / 3) (2 * (δ / 3)))
    (hρsmooth : ContDiff ℝ 2 ρ) (hρcompact : HasCompactSupport ρ)
    (hI : ∀ y : ℝ, Integrable (fun r => ρ r * V (y - r)))
    (hg : ContDiff ℝ 2 (fun y => ∫ r, ρ r * V (y - r))) :
    ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable (fun t => ∫ r, ρ r * V (t - r)) y ∧
      X.generator (fun t => ∫ r, ρ r * V (t - r)) y -
        q * (∫ r, ρ r * V (y - r)) ≤ (if y ≤ b then 0 else K) := by
  intro y hy hyC
  obtain ⟨hW, hD1, hD2, hv, hd1, hd2⟩ :=
    unsigned_avram_locmoll_interior_jet_interchange X q w V ρ C hC δ hδ
      hw_smooth hVeq hVmono hVnonneg hVzero hρI hρnorm
      hρpos hρsupport hρsmooth hρcompact hI hg y hy hyC
  obtain ⟨hi, hJ, hj⟩ :=
    unsigned_avram_locmoll_jump_integral_interchange X q w V ρ C hC δ hδ
      hw_smooth hVeq hVmono hVnonneg hVzero hρI hρnorm
      hρpos hρsupport hρsmooth hρcompact hI hg y hy hyC hD1 hd1
  refine ⟨hi, ?_⟩
  unfold SpectrallyNegativeLevy.generator
  rw [hd1, hd2, hj, hv]
  let M : ℝ := if y ≤ b then 0 else K
  let H : ℝ → ℝ := fun r =>
    X.σ^2/2*(ρ r*iteratedDeriv 2 w (y-r)) +
    X.c*(ρ r*deriv w (y-r)) +
    ρ r*(∫ z in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand w (y-r) z ∂X.ν) -
    q*(ρ r*w (y-r))
  have hH : Integrable H :=
    (((hD2.const_mul (X.σ^2/2)).add (hD1.const_mul X.c)).add hJ).sub
      (hW.const_mul q)
  have hbound : H ≤ᵐ[volume] (fun r => ρ r*M) := by
    filter_upwards [hρpos,hρsupport] with r hp hs
    by_cases hz : ρ r = 0
    · simp [H,hz]
    · have hr := hs hz
      have hpos : 0 < y-r := by linarith [hr.2]
      have hlt : ENNReal.ofReal (y-r) < C :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < y)).2
          (by linarith [hr.1])) hyC
      have h := hw_hjb (y-r) hpos hlt
      have hM : (if y-r ≤ b then 0 else K) ≤ M := by
        by_cases hb : y ≤ b
        · have hb' : y-r ≤ b := by linarith [hr.1]
          simp [M,hb,hb']
        · by_cases hb' : y-r ≤ b <;> simp [M,hb,hb',hK]
      have hh := mul_le_mul_of_nonneg_left (h.trans hM) hp
      unfold SpectrallyNegativeLevy.generator at hh
      dsimp [H]
      nlinarith only [hh]
  have h := integral_mono_ae hH (hρI.mul_const M) hbound
  let F1 : ℝ → ℝ := fun r => X.σ^2/2*(ρ r*iteratedDeriv 2 w (y-r))
  let F2 : ℝ → ℝ := fun r => X.c*(ρ r*deriv w (y-r))
  let F3 : ℝ → ℝ := fun r => ρ r*(∫ z in Iio (0:ℝ),
    SpectrallyNegativeLevy.generatorIntegrand w (y-r) z ∂X.ν)
  let F4 : ℝ → ℝ := fun r => q*(ρ r*w (y-r))
  have h1 : Integrable F1 := hD2.const_mul _
  have h2 : Integrable F2 := hD1.const_mul _
  have h3 : Integrable F3 := hJ
  have h4 : Integrable F4 := hW.const_mul _
  change (∫ r, (F1+F2+F3) r - F4 r) ≤ (∫ r, ρ r*M) at h
  rw [integral_sub ((h1.add h2).add h3) h4] at h
  change (∫ r, (F1+F2) r + F3 r) - (∫ r, F4 r) ≤ _ at h
  rw [integral_add (h1.add h2) h3] at h
  change (∫ r, F1 r + F2 r) + (∫ r, F3 r) - (∫ r, F4 r) ≤ _ at h
  rw [integral_add h1 h2] at h
  dsimp [F1,F2,F3,F4] at h
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_mul_const, hρnorm, one_mul] at h
  exact h
