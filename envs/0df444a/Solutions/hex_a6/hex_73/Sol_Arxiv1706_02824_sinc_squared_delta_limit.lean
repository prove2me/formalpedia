-- Prove2me | solution 1 for Arxiv1706_02824.sinc_squared_delta_limit
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T16:14:55.256537+00:00
-- url     : https://prove2.me/submissions/2643a141-01d7-45fd-b4f6-24c8a969c98b

import Mathlib
import Definitions.hex_d6.hex_df.Def_Arxiv1706_02824_Basic

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ComplexConjugate FourierTransform Convolution

open Arxiv1706_02824

private lemma fejerKernelT_nonneg {T : ℝ} (hT : 0 ≤ T) (ν : ℝ) : 0 ≤ fejerKernelT T ν :=
  mul_nonneg hT (sq_nonneg _)

private lemma fejerKernelT_le_self {T : ℝ} (hT : 0 ≤ T) (ν : ℝ) : fejerKernelT T ν ≤ T := by
  unfold fejerKernelT
  have h1 : Real.sinc (π * ν * T) ^ 2 ≤ 1 := by
    have h := Real.abs_sinc_le_one (π * ν * T)
    nlinarith [sq_abs (Real.sinc (π * ν * T)), abs_nonneg (Real.sinc (π * ν * T))]
  nlinarith

private lemma fejerKernelT_le_inv_sq {T : ℝ} (hT : 0 < T) {ν : ℝ} (hν : ν ≠ 0) :
    fejerKernelT T ν ≤ (π ^ 2 * T)⁻¹ * (ν ^ 2)⁻¹ := by
  unfold fejerKernelT
  have hne : π * ν * T ≠ 0 := mul_ne_zero (mul_ne_zero pi_ne_zero hν) hT.ne'
  rw [Real.sinc_of_ne_zero hne, div_pow]
  have hsin : Real.sin (π * ν * T) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hden_pos : 0 < (π * ν * T) ^ 2 := sq_pos_of_ne_zero hne
  have h1 : T * (Real.sin (π * ν * T) ^ 2 / (π * ν * T) ^ 2) ≤ T * (1 / (π * ν * T) ^ 2) := by
    gcongr
  refine h1.trans (le_of_eq ?_)
  field_simp [pi_ne_zero, hν, hT.ne']

private lemma integrable_fejerKernelT {T : ℝ} (hT : 0 < T) : Integrable (fejerKernelT T) := by
  have hdom : Integrable (fun ν : ℝ => (2 * T + 2 * (π ^ 2 * T)⁻¹) * (1 + ν ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine hdom.mono' (by unfold fejerKernelT; fun_prop) (Eventually.of_forall fun ν => ?_)
  rw [Real.norm_of_nonneg (fejerKernelT_nonneg hT.le ν)]
  have hpos : 0 < 1 + ν ^ 2 := by positivity
  by_cases h1 : |ν| ≤ 1
  · have hsq : ν ^ 2 ≤ 1 := by
      have := sq_abs ν
      nlinarith [abs_nonneg ν]
    have hle1 : fejerKernelT T ν ≤ T := fejerKernelT_le_self hT.le ν
    have hle2 : T ≤ (2 * T + 2 * (π ^ 2 * T)⁻¹) * (1 + ν ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ hpos]
      have hinv : 0 ≤ (π ^ 2 * T)⁻¹ := by positivity
      nlinarith
    exact hle1.trans hle2
  · push Not at h1
    have hν : ν ≠ 0 := by intro h0; simp [h0] at h1; linarith
    have hsq : 1 ≤ ν ^ 2 := by
      have := sq_abs ν
      nlinarith [abs_nonneg ν]
    have hle1 := fejerKernelT_le_inv_sq hT hν
    have hle2 : (π ^ 2 * T)⁻¹ * (ν ^ 2)⁻¹ ≤ (2 * T + 2 * (π ^ 2 * T)⁻¹) * (1 + ν ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ hpos]
      have hν2 : 0 < ν ^ 2 := sq_pos_of_ne_zero hν
      have hinv : 0 < (π ^ 2 * T)⁻¹ := by positivity
      have hstep : (π ^ 2 * T)⁻¹ * (ν ^ 2)⁻¹ * (1 + ν ^ 2) ≤ (π ^ 2 * T)⁻¹ * (ν ^ 2)⁻¹ * (2 * ν ^ 2) := by
        gcongr; linarith
      have hsimp : (π ^ 2 * T)⁻¹ * (ν ^ 2)⁻¹ * (2 * ν ^ 2) = 2 * (π ^ 2 * T)⁻¹ := by
        field_simp [hν2.ne']
      linarith
    exact hle1.trans hle2

private lemma fourier_boxcar {T : ℝ} (hT : 0 < T) (ν : ℝ) :
    𝓕 ((Set.Ioc (-T / 2) (T / 2)).indicator (fun _ => (1 : ℂ))) ν =
      ((T * Real.sinc (π * ν * T) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hrew : (fun x : ℝ => Complex.exp (((-2 * π * x * ν : ℝ) : ℂ) * Complex.I) •
      (Set.Ioc (-T / 2) (T / 2)).indicator (fun _ => (1 : ℂ)) x) =
      (Set.Ioc (-T / 2) (T / 2)).indicator
        (fun x : ℝ => Complex.exp ((-(2 * π * Complex.I * (ν : ℂ))) * (x : ℂ))) := by
    ext x
    by_cases hx : x ∈ Set.Ioc (-T / 2) (T / 2)
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, mul_one]
      congr 1; push_cast; ring
    · simp [Set.indicator_of_notMem hx]
  rw [hrew, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -T / 2 ≤ T / 2)]
  by_cases hν : ν = 0
  · subst hν
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, Real.sinc_zero]
    push_cast; ring
  · have hc : -(2 * π * Complex.I * (ν : ℂ)) ≠ 0 := by
      simp [pi_ne_zero, Complex.I_ne_zero, hν]
    rw [integral_exp_mul_complex hc]
    have hsin : Complex.exp (-(2 * π * Complex.I * (ν : ℂ)) * ((T / 2 : ℝ) : ℂ)) -
        Complex.exp (-(2 * π * Complex.I * (ν : ℂ)) * ((-T / 2 : ℝ) : ℂ)) =
        -(2 * Complex.I * Complex.sin ((π * ν * T : ℝ) : ℂ)) := by
      rw [Complex.sin]
      have h1 : -(2 * π * Complex.I * (ν : ℂ)) * ((T / 2 : ℝ) : ℂ) =
          -(((π * ν * T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      have h2 : -(2 * π * Complex.I * (ν : ℂ)) * ((-T / 2 : ℝ) : ℂ) =
          ((π * ν * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rw [hsin, ← Complex.ofReal_sin, Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero pi_ne_zero hν) hT.ne')]
    push_cast
    field_simp [Complex.I_ne_zero, pi_ne_zero, hν, hT.ne']

private lemma boxcar_conv_eq (T : ℝ) (t : ℝ) :
    ((Set.Ioc (-T / 2) (T / 2)).indicator (fun _ => (1 : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (Set.Ioc (-T / 2) (T / 2)).indicator (fun _ => (1 : ℂ))) t =
      ((max (T - |t|) 0 : ℝ) : ℂ) := by
  change ∫ s : ℝ, (Set.Ioc (-T / 2) (T / 2)).indicator (fun _ => (1 : ℂ)) s *
      (Set.Ioc (-T / 2) (T / 2)).indicator (fun _ => (1 : ℂ)) (t - s) = _
  have hae : (fun s : ℝ => (Set.Ioc (-T / 2) (T / 2)).indicator (fun _ => (1 : ℂ)) s *
      (Set.Ioc (-T / 2) (T / 2)).indicator (fun _ => (1 : ℂ)) (t - s)) =ᵐ[volume]
      (Set.Ioc (max (-T / 2) (t - T / 2)) (min (T / 2) (t + T / 2))).indicator (fun _ => (1 : ℂ)) := by
    have hnull : ∀ᵐ s : ℝ ∂volume, s ≠ t - T / 2 ∧ s ≠ t + T / 2 := by
      have h1 : ({t - T / 2} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton _
      have h2 : ({t + T / 2} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton _
      filter_upwards [h1, h2] with s hs1 hs2
      exact ⟨hs1, hs2⟩
    filter_upwards [hnull] with s ⟨hs1, hs2⟩
    by_cases hA : s ∈ Set.Ioc (-T / 2) (T / 2)
    · by_cases hB : t - s ∈ Set.Ioc (-T / 2) (T / 2)
      · have hC : s ∈ Set.Ioc (max (-T / 2) (t - T / 2)) (min (T / 2) (t + T / 2)) := by
          simp only [Set.mem_Ioc, max_lt_iff, le_min_iff] at hA hB ⊢
          refine ⟨⟨hA.1, ?_⟩, ⟨hA.2, ?_⟩⟩
          · exact lt_of_le_of_ne (by linarith) hs1.symm
          · linarith
        simp [Set.indicator_of_mem hA, Set.indicator_of_mem hB, Set.indicator_of_mem hC]
      · have hC : s ∉ Set.Ioc (max (-T / 2) (t - T / 2)) (min (T / 2) (t + T / 2)) := by
          simp only [Set.mem_Ioc, max_lt_iff, le_min_iff] at hA hB ⊢
          intro ⟨⟨_, h2⟩, ⟨_, h4⟩⟩
          exact hB ⟨by linarith [lt_of_le_of_ne h4 hs2], by linarith⟩
        simp [Set.indicator_of_mem hA, Set.indicator_of_notMem hB, Set.indicator_of_notMem hC]
    · have hC : s ∉ Set.Ioc (max (-T / 2) (t - T / 2)) (min (T / 2) (t + T / 2)) := by
        simp only [Set.mem_Ioc, max_lt_iff, le_min_iff] at hA ⊢
        intro ⟨⟨h1, _⟩, ⟨h3, _⟩⟩
        exact hA ⟨h1, h3⟩
      simp [Set.indicator_of_notMem hA, Set.indicator_of_notMem hC]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, setIntegral_const,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal', Complex.real_smul, mul_one]
  congr 1
  have hdiff : min (T / 2) (t + T / 2) - max (-T / 2) (t - T / 2) = T - |t| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_neg ht, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [hdiff]

private lemma integral_fejerKernelT_eq_one {T : ℝ} (hT : 0 < T) :
    ∫ ν : ℝ, fejerKernelT T ν = 1 := by
  let b : ℝ → ℂ := (Set.Ioc (-T / 2) (T / 2)).indicator (fun _ => (1 : ℂ))
  have hb : Integrable b :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  let Λ : ℝ → ℂ := b ⋆[ContinuousLinearMap.mul ℂ ℂ] b
  have hΛ_eq : Λ = fun t : ℝ => ((max (T - |t|) 0 : ℝ) : ℂ) := by
    ext t; exact boxcar_conv_eq T t
  have hΛ_cont : Continuous Λ := by
    rw [hΛ_eq]; fun_prop
  have hΛ_int : Integrable Λ := by
    rw [hΛ_eq]
    refine (by fun_prop : Continuous fun t : ℝ => ((max (T - |t|) 0 : ℝ) : ℂ)).integrable_of_hasCompactSupport
      (μ := volume) ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) ?_
    intro t ht
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero, max_eq_right_iff, not_le] at ht
    have habs : |t| ≤ T := by linarith
    exact abs_le.mp habs
  have hFΛ : 𝓕 Λ = fun ν : ℝ => ((T * fejerKernelT T ν : ℝ) : ℂ) := by
    ext ν
    rw [Real.fourier_mul_convolution_eq hb hb ν, fourier_boxcar hT ν]
    unfold fejerKernelT
    push_cast; ring
  have hFΛ_int : Integrable (𝓕 Λ) := by
    rw [hFΛ]
    exact Complex.ofRealCLM.integrable_comp ((integrable_fejerKernelT hT).const_mul T)
  have hinv := hΛ_int.fourierInv_fourier_eq hFΛ_int (v := (0 : ℝ)) hΛ_cont.continuousAt
  rw [Real.fourierInv_eq, hFΛ] at hinv
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at hinv
  rw [integral_complex_ofReal] at hinv
  have hΛ0 : Λ 0 = (T : ℂ) := by
    rw [hΛ_eq]; simp [hT.le]
  rw [hΛ0] at hinv
  have hreal : ∫ ν : ℝ, T * fejerKernelT T ν = T := Complex.ofReal_injective hinv
  rw [integral_const_mul] at hreal
  exact mul_left_cancel₀ hT.ne' (by linarith)

private lemma fejer_tail_bound {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    ∫ ν in {ν : ℝ | δ ≤ |ν|}, fejerKernelT T ν ≤ 2 / (π ^ 2 * T * δ) := by
  have hset : {ν : ℝ | δ ≤ |ν|} = Set.Iic (-δ) ∪ Set.Ici δ := by
    ext ν; simp [le_abs, le_neg, or_comm]
  have hdisj : Disjoint (Set.Iic (-δ)) (Set.Ici δ) := by
    rw [Set.disjoint_left]
    intro ν h1 h2
    simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2
    linarith
  have hint : Integrable (fejerKernelT T) := integrable_fejerKernelT hT
  rw [hset, setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn]
  have hpos_int : ∫ ν in Set.Ici δ, fejerKernelT T ν ≤ (π ^ 2 * T * δ)⁻¹ := by
    have hrpow : IntegrableOn (fun ν : ℝ => (π ^ 2 * T)⁻¹ * ν ^ (-2 : ℝ)) (Set.Ioi δ) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ).const_mul _
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hle : ∫ ν in Set.Ioi δ, fejerKernelT T ν ≤
        ∫ ν in Set.Ioi δ, (π ^ 2 * T)⁻¹ * ν ^ (-2 : ℝ) := by
      refine setIntegral_mono_on hint.integrableOn hrpow measurableSet_Ioi fun ν hν => ?_
      have hνpos : 0 < ν := lt_trans hδ hν
      have hpow : ν ^ (-2 : ℝ) = (ν ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hνpos.le, Real.rpow_natCast]
      rw [hpow]
      exact fejerKernelT_le_inv_sq hT hνpos.ne'
    refine hle.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ]
    have hpow1 : δ ^ ((-2 : ℝ) + 1) = δ⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow1]
    field_simp [pi_ne_zero, hT.ne', hδ.ne']
    ring
  have hneg_int : ∫ ν in Set.Iic (-δ), fejerKernelT T ν = ∫ ν in Set.Ici δ, fejerKernelT T ν := by
    have heven : ∀ ν : ℝ, fejerKernelT T (-ν) = fejerKernelT T ν := by
      intro ν; unfold fejerKernelT
      rw [show π * -ν * T = -(π * ν * T) by ring, Real.sinc_neg]
    have hcomp : ∫ ν in Set.Iic (-δ), fejerKernelT T ν =
        ∫ ν in Set.Ici δ, fejerKernelT T (-ν) := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
      rw [← MeasureTheory.integral_neg_eq_self]
      congr 1; ext ν
      by_cases h : δ ≤ ν
      · have h' : -ν ≤ -δ := by linarith
        simp [Set.mem_Ici, Set.mem_Iic, h, h']
      · have h' : ¬(-ν ≤ -δ) := by linarith
        simp [Set.mem_Ici, Set.mem_Iic, h, h']
    rw [hcomp]
    simp_rw [heven]
  rw [hneg_int]
  linarith [show 2 * (π ^ 2 * T * δ)⁻¹ = 2 / (π ^ 2 * T * δ) by ring]

private lemma tendsto_fejer_integral_of_bounded_continuousAt
    (g : ℝ → ℂ) (hg_meas : AEStronglyMeasurable g volume)
    (M : ℝ) (hM : ∀ ν, ‖g ν‖ ≤ M) (hg0 : ContinuousAt g 0) :
    Tendsto (fun T : ℝ => ∫ ν : ℝ, (fejerKernelT T ν : ℂ) * g ν) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (g 0)) (hM 0)
  rw [Metric.continuousAt_iff] at hg0
  obtain ⟨δ, hδ, hδ_bound⟩ := hg0 (ε / 2) (half_pos hε)
  let C : ℝ := 4 * (M + 1) / (π ^ 2 * δ)
  refine ⟨max 1 (2 * C / ε + 1), fun T hT => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hT)
  have hTbig : 2 * C / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hf_int : Integrable (fejerKernelT T) := integrable_fejerKernelT hTpos
  have hf_one : ∫ ν : ℝ, fejerKernelT T ν = 1 := integral_fejerKernelT_eq_one hTpos
  have hfg_int : Integrable (fun ν : ℝ => (fejerKernelT T ν : ℂ) * g ν) := by
    refine (hf_int.mul_const M).mono' ?_ (Eventually.of_forall fun ν => ?_)
    · exact (Complex.continuous_ofReal.comp (by unfold fejerKernelT; fun_prop)).aestronglyMeasurable.mul hg_meas
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernelT_nonneg hTpos.le ν)]
      exact mul_le_mul_of_nonneg_left (hM ν) (fejerKernelT_nonneg hTpos.le ν)
  have hfc_int : Integrable (fun ν : ℝ => (fejerKernelT T ν : ℂ) * g 0) :=
    hf_int.ofReal.mul_const (g 0)
  have hsub : (∫ ν : ℝ, (fejerKernelT T ν : ℂ) * g ν) - g 0 =
      ∫ ν : ℝ, (fejerKernelT T ν : ℂ) * (g ν - g 0) := by
    have h1 : g 0 = ∫ ν : ℝ, (fejerKernelT T ν : ℂ) * g 0 := by
      rw [integral_mul_const, integral_complex_ofReal, hf_one, Complex.ofReal_one, one_mul]
    conv_lhs => rw [h1]
    rw [← integral_sub hfg_int hfc_int]
    congr 1; ext ν; ring
  rw [dist_eq_norm, hsub]
  have hnorm_le : ‖∫ ν : ℝ, (fejerKernelT T ν : ℂ) * (g ν - g 0)‖ ≤
      ∫ ν : ℝ, fejerKernelT T ν * ‖g ν - g 0‖ := by
    calc ‖∫ ν : ℝ, (fejerKernelT T ν : ℂ) * (g ν - g 0)‖
        ≤ ∫ ν : ℝ, ‖(fejerKernelT T ν : ℂ) * (g ν - g 0)‖ := norm_integral_le_integral_norm _
      _ = ∫ ν : ℝ, fejerKernelT T ν * ‖g ν - g 0‖ := by
          congr 1; ext ν
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernelT_nonneg hTpos.le ν)]
  have hprod_int : Integrable (fun ν : ℝ => fejerKernelT T ν * ‖g ν - g 0‖) := by
    refine (hf_int.mul_const (2 * M)).mono' ?_ (Eventually.of_forall fun ν => ?_)
    · exact (by unfold fejerKernelT; fun_prop : Continuous (fejerKernelT T)).aestronglyMeasurable.mul
        (hg_meas.sub aestronglyMeasurable_const).norm
    · rw [Real.norm_of_nonneg (mul_nonneg (fejerKernelT_nonneg hTpos.le ν) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (fejerKernelT_nonneg hTpos.le ν)
      calc ‖g ν - g 0‖ ≤ ‖g ν‖ + ‖g 0‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM ν) (hM 0)
        _ = 2 * M := by ring
  let S : Set ℝ := {ν : ℝ | δ ≤ |ν|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hsplit : ∫ ν : ℝ, fejerKernelT T ν * ‖g ν - g 0‖ =
      (∫ ν in Sᶜ, fejerKernelT T ν * ‖g ν - g 0‖) +
      (∫ ν in S, fejerKernelT T ν * ‖g ν - g 0‖) := by
    rw [add_comm, integral_add_compl hS_meas hprod_int]
  have hinner : ∫ ν in Sᶜ, fejerKernelT T ν * ‖g ν - g 0‖ ≤ ε / 2 := by
    have h1 : ∫ ν in Sᶜ, fejerKernelT T ν * ‖g ν - g 0‖ ≤
        ∫ ν in Sᶜ, fejerKernelT T ν * (ε / 2) := by
      refine setIntegral_mono_on hprod_int.integrableOn (hf_int.mul_const _).integrableOn
        hS_meas.compl fun ν hν => ?_
      have hlt : |ν| < δ := by simpa [S] using hν
      have hdist : ‖g ν - g 0‖ < ε / 2 := by
        simpa [Real.dist_eq, dist_eq_norm] using hδ_bound (by simpa [Real.dist_eq] using hlt)
      exact mul_le_mul_of_nonneg_left hdist.le (fejerKernelT_nonneg hTpos.le ν)
    have h2 : ∫ ν in Sᶜ, fejerKernelT T ν * (ε / 2) ≤ ∫ ν : ℝ, fejerKernelT T ν * (ε / 2) := by
      refine setIntegral_le_integral (hf_int.mul_const _) (Eventually.of_forall fun ν => ?_)
      exact mul_nonneg (fejerKernelT_nonneg hTpos.le ν) (half_pos hε).le
    have h3 : ∫ ν : ℝ, fejerKernelT T ν * (ε / 2) = ε / 2 := by
      rw [integral_mul_const, hf_one, one_mul]
    linarith
  have houter : ∫ ν in S, fejerKernelT T ν * ‖g ν - g 0‖ < ε / 2 := by
    have h1 : ∫ ν in S, fejerKernelT T ν * ‖g ν - g 0‖ ≤
        ∫ ν in S, fejerKernelT T ν * (2 * (M + 1)) := by
      refine setIntegral_mono_on hprod_int.integrableOn (hf_int.mul_const _).integrableOn
        hS_meas fun ν _ => ?_
      have hb : ‖g ν - g 0‖ ≤ 2 * (M + 1) := by
        calc ‖g ν - g 0‖ ≤ ‖g ν‖ + ‖g 0‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM ν) (hM 0)
          _ ≤ 2 * (M + 1) := by linarith
      exact mul_le_mul_of_nonneg_left hb (fejerKernelT_nonneg hTpos.le ν)
    rw [integral_mul_const] at h1
    have htail := fejer_tail_bound hTpos hδ
    have h2 : (∫ ν in S, fejerKernelT T ν) * (2 * (M + 1)) ≤
        (2 / (π ^ 2 * T * δ)) * (2 * (M + 1)) := by
      gcongr
    have h3 : (2 / (π ^ 2 * T * δ)) * (2 * (M + 1)) = C / T := by
      dsimp only [C]; field_simp [pi_ne_zero, hTpos.ne', hδ.ne']; ring
    have hCpos : 0 < C := by dsimp only [C]; positivity
    have h4 : C / T < ε / 2 := by
      rw [div_lt_div_iff₀ hTpos zero_lt_two]
      have h5 : 2 * C / ε < T := by linarith
      have h6 : 2 * C < T * ε := (div_lt_iff₀ hε).mp h5
      linarith
    linarith
  linarith

theorem solution :
    Tendsto (fun T : ℝ => fejerKernelT T 0) atTop atTop ∧
    (∀ ν : ℝ, ν ≠ 0 → Tendsto (fun T : ℝ => fejerKernelT T ν) atTop (𝓝 0)) ∧
    (∀ T : ℝ, 0 < T → ∫ ν : ℝ, fejerKernelT T ν = 1) ∧
    (∀ g : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      Tendsto (fun T : ℝ => ∫ ν : ℝ, (fejerKernelT T ν : ℂ) * g ν) atTop (𝓝 (g 0))) ∧
    (∀ ν : ℝ, Tendsto (fun T : ℝ => Real.sinc (π * ν * T) ^ 2) (𝓝 0) (𝓝 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun T : ℝ => fejerKernelT T 0) = id := by
      ext T; simp [fejerKernelT]
    rw [heq]; exact tendsto_id
  · intro ν hν
    refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Tendsto.const_mul_atTop (by positivity : 0 < π ^ 2 * ν ^ 2) tendsto_id))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact fejerKernelT_nonneg hT.le ν
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      refine (fejerKernelT_le_inv_sq hT hν).trans (le_of_eq ?_)
      dsimp only [id]
      field_simp [pi_ne_zero, hν, hT.ne']
  · intro T hT
    exact integral_fejerKernelT_eq_one hT
  · intro g hg_diff hg_supp
    have hg_cont : Continuous g := hg_diff.continuous
    obtain ⟨M, hM⟩ := hg_cont.bounded_above_of_compact_support hg_supp
    exact tendsto_fejer_integral_of_bounded_continuousAt g hg_cont.aestronglyMeasurable M hM hg_cont.continuousAt
  · intro ν
    have hcont : Continuous (fun T : ℝ => Real.sinc (π * ν * T) ^ 2) := by
      exact (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
