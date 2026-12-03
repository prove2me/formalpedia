-- Prove2me | solution 1 for Arxiv1801_00461.model_case_x_pm_half
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:36:18.96996+00:00
-- url     : https://prove2.me/submissions/dfe1f601-17d2-43b7-a811-8f7eb35e21af

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_39.hex_c9.Thm_Arxiv1801_00461_model_apparent_conductivity_deviation

open MeasureTheory Filter Topology Arxiv1801_00461

private lemma integral_inv_upper (x δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (∫ y in (1 + δ)..(1 / δ), 1 / ((y ^ 2 - 1) * y ^ x)) =
      ∫ t in δ..(1 / (1 + δ)), t ^ x / (1 - t ^ 2) := by
  have ha_le : δ ≤ 1 / (1 + δ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hderiv : ∀ t ∈ Set.uIcc δ (1 / (1 + δ)), HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le ha_le] at ht
    exact hasDerivAt_inv (by linarith [ht.1])
  have hcont_d : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.uIcc δ (1 / (1 + δ))) := by
    rw [Set.uIcc_of_le ha_le]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).neg.continuousWithinAt
  have hcont_f : ContinuousOn (fun y : ℝ => 1 / ((y ^ 2 - 1) * y ^ x))
      ((fun s : ℝ => s⁻¹) '' Set.uIcc δ (1 / (1 + δ))) := by
    intro y hy
    rcases hy with ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le ha_le] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 (by rw [div_lt_one (by linarith)]; linarith)
    have hgt1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
    have hden : ((t⁻¹) ^ 2 - 1) * (t⁻¹) ^ x ≠ 0 :=
      mul_ne_zero (by nlinarith) (Real.rpow_pos_of_pos (inv_pos.mpr ht0) x).ne'
    have hcp : ContinuousAt (fun s : ℝ => s ^ x) t⁻¹ :=
      Real.continuousAt_rpow_const t⁻¹ x (Or.inl (inv_pos.mpr ht0).ne')
    exact (continuousAt_const.div (((continuousAt_id.pow 2).sub continuousAt_const).mul hcp) hden).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := δ) (b := 1 / (1 + δ))
    (f := fun s : ℝ => s⁻¹) (f' := fun s : ℝ => -(s ^ 2)⁻¹)
    (g := fun y : ℝ => 1 / ((y ^ 2 - 1) * y ^ x)) hderiv hcont_d hcont_f
  have hinv1 : (1 / (1 + δ))⁻¹ = 1 + δ := by field_simp
  have hinv2 : δ⁻¹ = 1 / δ := (one_div δ).symm
  rw [hinv1, hinv2, intervalIntegral.integral_symm (1 + δ) (1 / δ)] at hsub
  dsimp only [Function.comp_apply] at hsub
  have heq : (∫ t in δ..(1 / (1 + δ)), (1 / (((t⁻¹) ^ 2 - 1) * (t⁻¹) ^ x)) * -(t ^ 2)⁻¹) =
      -(∫ t in δ..(1 / (1 + δ)), t ^ x / (1 - t ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le ha_le] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 (by rw [div_lt_one (by linarith)]; linarith)
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    rw [Real.inv_rpow ht0.le x]
    have htx : t ^ x ≠ 0 := (Real.rpow_pos_of_pos ht0 x).ne'
    have htnz : t ≠ 0 := ht0.ne'
    field_simp
  linarith

private lemma kernelTrunc_eq_folded_add_rem (x δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    kernelTrunc x δ =
      (∫ t in δ..(1 - δ), (t ^ x - t ^ (-x)) / (1 - t ^ 2)) +
        ∫ t in (1 - δ)..(1 / (1 + δ)), t ^ x / (1 - t ^ 2) := by
  unfold kernelTrunc
  rw [integral_inv_upper x δ hδ0 hδ1]
  have hcont_pos : ∀ a b : ℝ, 0 < a → b < 1 → a ≤ b →
      IntervalIntegrable (fun t : ℝ => t ^ x / (1 - t ^ 2)) volume a b := by
    intro a b ha hb hab
    refine ContinuousOn.intervalIntegrable_of_Icc hab fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hcp : ContinuousAt (fun s : ℝ => s ^ x) t :=
      Real.continuousAt_rpow_const t x (Or.inl ht0.ne')
    exact (hcp.div (continuousAt_const.sub (continuousAt_id.pow 2)) hden).continuousWithinAt
  have h1m_le : 1 - δ ≤ 1 / (1 + δ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hi_left := hcont_pos δ (1 - δ) hδ0 (by linarith) (by linarith)
  have hi_right := hcont_pos (1 - δ) (1 / (1 + δ)) (by linarith) (by rw [div_lt_one (by linarith)]; linarith) h1m_le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
  have hi_lower : IntervalIntegrable (fun y : ℝ => 1 / ((y ^ 2 - 1) * y ^ x)) volume δ (1 - δ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hden : (t ^ 2 - 1) * t ^ x ≠ 0 := mul_ne_zero (by nlinarith) (Real.rpow_pos_of_pos ht0 x).ne'
    have hcp : ContinuousAt (fun s : ℝ => s ^ x) t := Real.continuousAt_rpow_const t x (Or.inl ht0.ne')
    exact (continuousAt_const.div (((continuousAt_id.pow 2).sub continuousAt_const).mul hcp) hden).continuousWithinAt
  rw [← add_assoc, ← intervalIntegral.integral_add hi_lower hi_left]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith)] at ht
  have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
  have ht1 : t < 1 := by linarith [ht.2]
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have ht2m1 : t ^ 2 - 1 ≠ 0 := by nlinarith
  have htx : t ^ x ≠ 0 := (Real.rpow_pos_of_pos ht0 x).ne'
  rw [Real.rpow_neg ht0.le]
  field_simp
  ring

private lemma tendsto_rem_zero (x : ℝ) :
    Tendsto (fun δ : ℝ => ∫ t in (1 - δ)..(1 / (1 + δ)), t ^ x / (1 - t ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let C : ℝ := max (1 : ℝ) ((1 / 2 : ℝ) ^ x)
  have hC_pos : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖∫ t in (1 - δ)..(1 / (1 + δ)), t ^ x / (1 - t ^ 2)‖ ≤ C * δ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < 1 / 2 := hδ.2
    have hle : 1 - δ ≤ 1 / (1 + δ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - δ) (b := 1 / (1 + δ))
      (C := C * ((1 + δ) / δ)) (f := fun t : ℝ => t ^ x / (1 - t ^ 2)) ?_
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hnorm
      have hlen : 1 / (1 + δ) - (1 - δ) = δ ^ 2 / (1 + δ) := by field_simp; ring
      rw [hlen] at hnorm
      have hsimp : C * ((1 + δ) / δ) * (δ ^ 2 / (1 + δ)) = C * δ := by
        have h1 : 1 + δ ≠ 0 := by linarith
        have h2 : δ ≠ 0 := hδ0.ne'
        field_simp
      rwa [hsimp] at hnorm
    · intro t ht
      rw [Set.uIoc_of_le hle] at ht
      have ht_lo : (1 / 2 : ℝ) ≤ t := by linarith [ht.1]
      have ht_pos : 0 < t := by linarith
      have ht_le1 : t ≤ 1 := le_trans ht.2 (by rw [div_le_one (by linarith)]; linarith)
      have htx_le : t ^ x ≤ C := by
        by_cases hx : 0 ≤ x
        · exact le_trans ((Real.rpow_le_rpow ht_pos.le ht_le1 hx).trans (by simp)) (le_max_left _ _)
        · push Not at hx
          exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) ht_lo hx.le) (le_max_right _ _)
      have h1mt : δ / (1 + δ) ≤ 1 - t := by
        have : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp; ring
        linarith [ht.2]
      have h1mt2 : δ / (1 + δ) ≤ 1 - t ^ 2 := by
        have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
        rw [hfac]; nlinarith [ht_pos]
      have h1mt2_pos : 0 < 1 - t ^ 2 := lt_of_lt_of_le (by positivity) h1mt2
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht_pos.le x) h1mt2_pos.le)]
      calc t ^ x / (1 - t ^ 2)
          ≤ C / (δ / (1 + δ)) := div_le_div₀ hC_pos htx_le (by positivity) h1mt2
        _ = C * ((1 + δ) / δ) := by field_simp
  have hCδ : Tendsto (fun δ : ℝ => C * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => C * δ) (𝓝 (0 : ℝ)) (𝓝 (C * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound hCδ

private lemma hasDerivAt_neg_two_arctan_sqrt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ => -2 * Real.arctan (Real.sqrt s))
      ((t ^ (1 / 2 : ℝ) - t ^ (-(1 / 2 : ℝ))) / (1 - t ^ 2)) t := by
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht0.ne'
  have hd_comp := (Real.hasDerivAt_arctan (Real.sqrt t)).comp t hd_sqrt
  have hd_mul := hd_comp.const_mul (-2 : ℝ)
  refine hd_mul.congr_deriv ?_
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  rw [hsq]
  have hrt : t ^ (1 / 2 : ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
  have hrt_neg : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht0.le, hrt]
  rw [hrt, hrt_neg]
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hs_ne : Real.sqrt t ≠ 0 := hs_pos.ne'
  have h1pt : 1 + t ≠ 0 := by linarith
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hsq' : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  field_simp
  nlinarith [hsq']

private lemma tendsto_kernelTrunc_half :
    Tendsto (kernelTrunc (1 / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (-(Real.pi / 2))) := by
  have h1 : Tendsto (fun δ : ℝ => -2 * Real.arctan (Real.sqrt (1 - δ)) - (-2 * Real.arctan (Real.sqrt δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(Real.pi / 2))) := by
    have ha : Tendsto (fun δ : ℝ => -2 * Real.arctan (Real.sqrt (1 - δ)))
        (𝓝 (0 : ℝ)) (𝓝 (-2 * Real.arctan (Real.sqrt (1 - 0)))) :=
      tendsto_const_nhds.mul (Real.continuous_arctan.continuousAt.tendsto.comp
        (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub tendsto_id)))
    have hb : Tendsto (fun δ : ℝ => -2 * Real.arctan (Real.sqrt δ))
        (𝓝 (0 : ℝ)) (𝓝 (-2 * Real.arctan (Real.sqrt 0))) :=
      tendsto_const_nhds.mul (Real.continuous_arctan.continuousAt.tendsto.comp
        (Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_id))
    have hsub : Tendsto (fun δ : ℝ => -2 * Real.arctan (Real.sqrt (1 - δ)) - (-2 * Real.arctan (Real.sqrt δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (-2 * Real.arctan (Real.sqrt (1 - 0)) - (-2 * Real.arctan (Real.sqrt 0)))) :=
      (ha.sub hb).mono_left nhdsWithin_le_nhds
    simp only [sub_zero, Real.sqrt_one, Real.arctan_one, Real.sqrt_zero, Real.arctan_zero,
      mul_zero] at hsub
    have hval : -2 * (Real.pi / 4) = -(Real.pi / 2) := by ring
    rwa [hval] at hsub
  have htot := h1.add (tendsto_rem_zero (1 / 2))
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
  rw [kernelTrunc_eq_folded_add_rem (1 / 2) δ hδ.1 hδ.2]
  congr 1
  have hle : δ ≤ 1 - δ := by linarith [hδ.2]
  have hcont : ContinuousOn (fun t : ℝ => (t ^ (1 / 2 : ℝ) - t ^ (-(1 / 2 : ℝ))) / (1 - t ^ 2))
      (Set.Icc δ (1 - δ)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hδ.1 ht.1
    have ht1 : t < 1 := by linarith [ht.2, hδ.1]
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hc1 := Real.continuousAt_rpow_const t (1 / 2 : ℝ) (Or.inl ht0.ne')
    have hc2 := Real.continuousAt_rpow_const t (-(1 / 2 : ℝ)) (Or.inl ht0.ne')
    exact ((hc1.sub hc2).div (continuousAt_const.sub (continuousAt_id.pow 2)) hden).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => -2 * Real.arctan (Real.sqrt s))
    (f' := fun t : ℝ => (t ^ (1 / 2 : ℝ) - t ^ (-(1 / 2 : ℝ))) / (1 - t ^ 2))
    (a := δ) (b := 1 - δ)
    (fun t ht => by
      rw [Set.uIcc_of_le hle] at ht
      exact hasDerivAt_neg_two_arctan_sqrt (lt_of_lt_of_le hδ.1 ht.1) (by linarith [ht.2, hδ.1]))
    (hcont.intervalIntegrable_of_Icc hle)
  exact hftc.symm

private lemma tendsto_kernelTrunc_neg_half :
    Tendsto (kernelTrunc (-1 / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
  have h1 : Tendsto (fun δ : ℝ => 2 * Real.arctan (Real.sqrt (1 - δ)) - (2 * Real.arctan (Real.sqrt δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
    have ha : Tendsto (fun δ : ℝ => 2 * Real.arctan (Real.sqrt (1 - δ)))
        (𝓝 (0 : ℝ)) (𝓝 (2 * Real.arctan (Real.sqrt (1 - 0)))) :=
      tendsto_const_nhds.mul (Real.continuous_arctan.continuousAt.tendsto.comp
        (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub tendsto_id)))
    have hb : Tendsto (fun δ : ℝ => 2 * Real.arctan (Real.sqrt δ))
        (𝓝 (0 : ℝ)) (𝓝 (2 * Real.arctan (Real.sqrt 0))) :=
      tendsto_const_nhds.mul (Real.continuous_arctan.continuousAt.tendsto.comp
        (Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_id))
    have hsub : Tendsto (fun δ : ℝ => 2 * Real.arctan (Real.sqrt (1 - δ)) - (2 * Real.arctan (Real.sqrt δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.arctan (Real.sqrt (1 - 0)) - (2 * Real.arctan (Real.sqrt 0)))) :=
      (ha.sub hb).mono_left nhdsWithin_le_nhds
    simp only [sub_zero, Real.sqrt_one, Real.arctan_one, Real.sqrt_zero, Real.arctan_zero,
      mul_zero] at hsub
    have hval : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rwa [hval] at hsub
  have htot := h1.add (tendsto_rem_zero (-1 / 2))
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
  rw [kernelTrunc_eq_folded_add_rem (-1 / 2) δ hδ.1 hδ.2]
  congr 1
  have hle : δ ≤ 1 - δ := by linarith [hδ.2]
  have hcont : ContinuousOn (fun t : ℝ => (t ^ (-1 / 2 : ℝ) - t ^ (-(-1 / 2 : ℝ))) / (1 - t ^ 2))
      (Set.Icc δ (1 - δ)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hδ.1 ht.1
    have ht1 : t < 1 := by linarith [ht.2, hδ.1]
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hc1 := Real.continuousAt_rpow_const t (-1 / 2 : ℝ) (Or.inl ht0.ne')
    have hc2 := Real.continuousAt_rpow_const t (-(-1 / 2 : ℝ)) (Or.inl ht0.ne')
    exact ((hc1.sub hc2).div (continuousAt_const.sub (continuousAt_id.pow 2)) hden).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => 2 * Real.arctan (Real.sqrt s))
    (f' := fun t : ℝ => (t ^ (-1 / 2 : ℝ) - t ^ (-(-1 / 2 : ℝ))) / (1 - t ^ 2))
    (a := δ) (b := 1 - δ)
    (fun t ht => by
      rw [Set.uIcc_of_le hle] at ht
      have hd := (hasDerivAt_neg_two_arctan_sqrt (lt_of_lt_of_le hδ.1 ht.1) (by linarith [ht.2, hδ.1])).neg
      have hfn : -(fun s : ℝ => -2 * Real.arctan (Real.sqrt s)) = (fun s : ℝ => 2 * Real.arctan (Real.sqrt s)) := by
        ext s; simp only [Pi.neg_apply]; ring
      rw [hfn] at hd
      refine hd.congr_deriv ?_
      have h1 : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
      rw [h1, neg_neg]
      ring)
    (hcont.intervalIntegrable_of_Icc hle)
  exact hftc.symm

private lemma omegaEpsDev_of_pos (eps0 kappa x ω : ℝ) (hω : 0 < ω) :
    omegaEpsDev eps0 kappa x ω = kappa / ω ^ (1 + x) := by
  unfold omegaEpsDev epsModel
  rw [add_sub_cancel_left, abs_of_pos hω]
  have hpow : ω ^ (2 + x) = ω * ω ^ (1 + x) := by
    rw [show (2 : ℝ) + x = 1 + (1 + x) by ring, Real.rpow_add hω, Real.rpow_one]
  rw [hpow]
  have hω0 : ω ≠ 0 := hω.ne'
  have hωx : ω ^ (1 + x) ≠ 0 := (Real.rpow_pos_of_pos hω (1 + x)).ne'
  field_simp

private lemma arg_one_add_I : Complex.arg (1 + Complex.I) = Real.pi / 4 := by
  have h : (1 : ℂ) + Complex.I = (Real.sqrt 2 : ℝ) *
      (Complex.cos (Real.pi / 4 : ℝ) + Complex.sin (Real.pi / 4 : ℝ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    apply Complex.ext
    · simp [hsq]
    · simp [hsq]
  rw [h, Complex.arg_real_mul _ (Real.sqrt_pos.mpr (by norm_num)),
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

private lemma arg_neg_one_add_I : Complex.arg (-1 + Complex.I) = 3 * Real.pi / 4 := by
  have h : (-1 : ℂ) + Complex.I = (Real.sqrt 2 : ℝ) *
      (Complex.cos (3 * Real.pi / 4 : ℝ) + Complex.sin (3 * Real.pi / 4 : ℝ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [hcos, hsin]
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    apply Complex.ext
    · simp [hsq]
    · simp [hsq]
  rw [h, Complex.arg_real_mul _ (Real.sqrt_pos.mpr (by norm_num)),
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

theorem solution (eps0 kappa : ℝ) (heps0 : 0 < eps0) (hkappa : 0 < kappa) :
    (∃ P : ℝ, Tendsto (kernelTrunc (1 / 2)) (𝓝[>] 0) (𝓝 P)) ∧
    (∃ P : ℝ, Tendsto (kernelTrunc (-1 / 2)) (𝓝[>] 0) (𝓝 P)) ∧
    kappaOne kappa (1 / 2) = -kappa ∧ kappaOne kappa (-1 / 2) = kappa ∧
    ∀ ω : ℝ, 0 < ω →
      HasHilbert (omegaEpsDev eps0 kappa (1 / 2)) ω (-kappa / ω ^ (3 / 2 : ℝ)) ∧
      HasHilbert (omegaEpsDev eps0 kappa (-1 / 2)) ω (kappa / ω ^ (1 / 2 : ℝ)) ∧
      omegaEpsDev eps0 kappa (1 / 2) ω / appCondDevModel eps0 kappa (1 / 2) ω = 1 ∧
      omegaEpsDev eps0 kappa (-1 / 2) ω / appCondDevModel eps0 kappa (-1 / 2) ω = -1 ∧
      ((appCondDevModel eps0 kappa (1 / 2) ω : ℂ) + Complex.I * omegaEpsDev eps0 kappa (1 / 2) ω) = (appCondDevModel eps0 kappa (1 / 2) ω : ℂ) * (1 + Complex.I) ∧
      ((appCondDevModel eps0 kappa (-1 / 2) ω : ℂ) + Complex.I * omegaEpsDev eps0 kappa (-1 / 2) ω) = (appCondDevModel eps0 kappa (-1 / 2) ω : ℂ) * (1 - Complex.I) ∧
      Complex.arg ((appCondDevModel eps0 kappa (1 / 2) ω : ℂ) + Complex.I * omegaEpsDev eps0 kappa (1 / 2) ω) = Real.pi / 4 ∧
      Complex.arg ((appCondDevModel eps0 kappa (-1 / 2) ω : ℂ) + Complex.I * omegaEpsDev eps0 kappa (-1 / 2) ω) = 3 * Real.pi / 4 := by
  have hp := tendsto_kernelTrunc_half
  have hm := tendsto_kernelTrunc_neg_half
  have hk_pos : kappaOne kappa (1 / 2) = -kappa := by
    unfold kappaOne
    rw [hp.limUnder_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have hk_neg : kappaOne kappa (-1 / 2) = kappa := by
    unfold kappaOne
    rw [hm.limUnder_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  refine ⟨⟨_, hp⟩, ⟨_, hm⟩, hk_pos, hk_neg, ?_⟩
  intro ω hω
  have hH_pos : HasHilbert (omegaEpsDev eps0 kappa (1 / 2)) ω (-kappa / ω ^ (3 / 2 : ℝ)) := by
    have h := (model_apparent_conductivity_deviation eps0 kappa (1 / 2) heps0 hkappa.le
      (by norm_num) (by norm_num)).2 ω hω
    rw [hk_pos, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
    exact h
  have hH_neg : HasHilbert (omegaEpsDev eps0 kappa (-1 / 2)) ω (kappa / ω ^ (1 / 2 : ℝ)) := by
    have h := (model_apparent_conductivity_deviation eps0 kappa (-1 / 2) heps0 hkappa.le
      (by norm_num) (by norm_num)).2 ω hω
    rw [hk_neg, show (1 : ℝ) + -1 / 2 = 1 / 2 by norm_num] at h
    exact h
  have hcond_pos : appCondDevModel eps0 kappa (1 / 2) ω = kappa / ω ^ (3 / 2 : ℝ) := by
    unfold appCondDevModel hilbert
    rw [hH_pos.2.limUnder_eq]
    ring
  have hcond_neg : appCondDevModel eps0 kappa (-1 / 2) ω = -(kappa / ω ^ (1 / 2 : ℝ)) := by
    unfold appCondDevModel hilbert
    rw [hH_neg.2.limUnder_eq]
  have hdev_pos : omegaEpsDev eps0 kappa (1 / 2) ω = kappa / ω ^ (3 / 2 : ℝ) := by
    rw [omegaEpsDev_of_pos eps0 kappa (1 / 2) ω hω, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
  have hdev_neg : omegaEpsDev eps0 kappa (-1 / 2) ω = kappa / ω ^ (1 / 2 : ℝ) := by
    rw [omegaEpsDev_of_pos eps0 kappa (-1 / 2) ω hω, show (1 : ℝ) + -1 / 2 = 1 / 2 by norm_num]
  have hpos1 : 0 < kappa / ω ^ (3 / 2 : ℝ) := div_pos hkappa (Real.rpow_pos_of_pos hω _)
  have hpos2 : 0 < kappa / ω ^ (1 / 2 : ℝ) := div_pos hkappa (Real.rpow_pos_of_pos hω _)
  have hfac1 : ((appCondDevModel eps0 kappa (1 / 2) ω : ℂ) + Complex.I * omegaEpsDev eps0 kappa (1 / 2) ω) =
      (appCondDevModel eps0 kappa (1 / 2) ω : ℂ) * (1 + Complex.I) := by
    rw [hcond_pos, hdev_pos]; ring
  have hfac2 : ((appCondDevModel eps0 kappa (-1 / 2) ω : ℂ) + Complex.I * omegaEpsDev eps0 kappa (-1 / 2) ω) =
      (appCondDevModel eps0 kappa (-1 / 2) ω : ℂ) * (1 - Complex.I) := by
    rw [hcond_neg, hdev_neg]; push_cast; ring
  refine ⟨hH_pos, hH_neg, ?_, ?_, hfac1, hfac2, ?_, ?_⟩
  · rw [hdev_pos, hcond_pos, div_self hpos1.ne']
  · rw [hdev_neg, hcond_neg, div_neg, div_self hpos2.ne']
  · rw [hfac1, hcond_pos, Complex.arg_real_mul (1 + Complex.I) hpos1, arg_one_add_I]
  · rw [hfac2, hcond_neg]
    have hrew : ((-(kappa / ω ^ (1 / 2 : ℝ)) : ℝ) : ℂ) * (1 - Complex.I) =
        ((kappa / ω ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (-1 + Complex.I) := by
      push_cast; ring
    rw [hrew, Complex.arg_real_mul (-1 + Complex.I) hpos2, arg_neg_one_add_I]
