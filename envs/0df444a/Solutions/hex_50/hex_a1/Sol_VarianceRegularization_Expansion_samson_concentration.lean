-- Prove2me | solution 1 for VarianceRegularization.Expansion.samson_concentration
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T12:28:05.271411+00:00
-- url     : https://prove2.me/submissions/467d25a6-28e9-4713-9d50-7afc9fdba085

import Mathlib

open MeasureTheory

section SamsonHelpers

open scoped Topology BigOperators ENNReal NNReal

/-! ### 1. Elementary Entropy Inequalities -/

private lemma zero_le_mul_log_sub_add {h : ℝ} (hh : 0 < h) :
    0 ≤ h * Real.log h - h + 1 := by
  have h1 : 1 - h⁻¹ ≤ Real.log h := Real.one_sub_inv_le_log_of_pos hh
  have h2 := mul_le_mul_of_nonneg_left h1 hh.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hh.ne'] at h2
  linarith

private lemma lower_entropy_ineq {h : ℝ} (hh : 0 < h) :
    (if h < 1 then (1 - h) ^ 2 / 2 else 0) ≤ h * Real.log h - h + 1 := by
  split_ifs with hlt
  · let ψ : ℝ → ℝ := fun x => x * Real.log x - x + 1 - (1 - x) ^ 2 / 2
    let ψ' : ℝ → ℝ := fun x => Real.log x - (x - 1)
    have hcont : ContinuousOn ψ (Set.Icc h 1) := by
      refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_id) continuousOn_const
      exact continuousOn_id.mul (Real.continuousOn_log.mono fun x hx =>
        ne_of_gt (lt_of_lt_of_le hh hx.1))
    have hderiv : ∀ x ∈ Set.Ioo h 1, HasDerivAt ψ (ψ' x) x := fun x hx => by
      have hx0 : 0 < x := lt_trans hh hx.1
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
      have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 / 2) (2 * (1 - x) ^ 1 * (-1) / 2) x := by
        have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        exact (hlin.pow 2).div_const 2
      have hsub := ((hd1.sub (hasDerivAt_id x)).add_const 1).sub hd2
      refine hsub.congr_deriv ?_
      dsimp [ψ']
      field_simp [hx0.ne']
      ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt hcont hderiv
    have hc_pos : 0 < c := lt_trans hh hc.1
    have hψ'c : ψ' c ≤ 0 := sub_nonpos.mpr (Real.log_le_sub_one_of_pos hc_pos)
    have hψ1 : ψ 1 = 0 := by dsimp [ψ]; simp
    have hdiv : (ψ 1 - ψ h) / (1 - h) ≤ 0 := hslope ▸ hψ'c
    have hnum : ψ 1 - ψ h ≤ 0 := by
      have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv (sub_pos.mpr hlt).le
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
    rw [hψ1] at hnum
    dsimp [ψ] at hnum
    linarith
  · exact zero_le_mul_log_sub_add hh

private lemma upper_entropy_ineq {h : ℝ} (hh : 0 < h) :
    (if 1 < h then (h - 1) ^ 2 / (2 * h) else 0) ≤ h * Real.log h - h + 1 := by
  split_ifs with hlt
  · let χ' : ℝ → ℝ := fun x => Real.log x - 1 / 2 + 1 / (2 * x ^ 2)
    have hχ'_nonneg : ∀ c : ℝ, 1 < c → 0 ≤ χ' c := fun c hc => by
      let χ'' : ℝ → ℝ := fun x => 1 / x - 1 / x ^ 3
      have hcont' : ContinuousOn χ' (Set.Icc 1 c) := by
        refine ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_const) ?_
        · exact Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
        · exact continuousOn_const.div (by fun_prop) fun x hx => by
            have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
            positivity
      have hderiv' : ∀ x ∈ Set.Ioo 1 c, HasDerivAt χ' (χ'' x) x := fun x hx => by
        have hx0 : 0 < x := lt_trans zero_lt_one hx.1
        have hlog := Real.hasDerivAt_log hx0.ne'
        have hinv2 : HasDerivAt (fun t : ℝ => 1 / (2 * t ^ 2)) (-(2 * (2 * x)) / (2 * x ^ 2) ^ 2) x := by
          have hp : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (2 * (2 * x)) x :=
            ((hasDerivAt_pow 2 x).const_mul 2).congr_deriv (by ring)
          have hfun : (fun t : ℝ => (2 * t ^ 2)⁻¹) = (fun t : ℝ => 1 / (2 * t ^ 2)) := by
            ext t; rw [one_div]
          rw [← hfun]
          exact hp.inv (by positivity)
        have hsum := (hlog.sub_const (1 / 2 : ℝ)).add hinv2
        refine hsum.congr_deriv ?_
        dsimp [χ'']
        field_simp [hx0.ne']
        ring
      obtain ⟨d, hd, hslope⟩ := exists_hasDerivAt_eq_slope χ' χ'' hc hcont' hderiv'
      have hd_pos : 0 < d := lt_trans zero_lt_one hd.1
      have hχ''_nn : 0 ≤ χ'' d := by
        dsimp [χ'']
        rw [sub_nonneg]
        refine div_le_div_of_nonneg_left zero_le_one hd_pos ?_
        calc
          d = d * 1 := (mul_one d).symm
          _ ≤ d * (d * d) := mul_le_mul_of_nonneg_left (by nlinarith [hd.1]) hd_pos.le
          _ = d ^ 3 := by ring
      have hχ'1 : χ' 1 = 0 := by dsimp [χ']; norm_num
      have hdiv : 0 ≤ (χ' c - χ' 1) / (c - 1) := hslope ▸ hχ''_nn
      rw [hχ'1, sub_zero] at hdiv
      have hmul := mul_nonneg hdiv (sub_pos.mpr hc).le
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hc.ne')] at hmul
    let χ : ℝ → ℝ := fun x => x * Real.log x - x + 1 - (x - 1) ^ 2 / (2 * x)
    have hcont : ContinuousOn χ (Set.Icc 1 h) := by
      refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_id) continuousOn_const
        exact continuousOn_id.mul (Real.continuousOn_log.mono fun x hx =>
          ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
        linarith [hx.1]
    have hderiv : ∀ x ∈ Set.Ioo 1 h, HasDerivAt χ (χ' x) x := fun x hx => by
      have hx0 : 0 < x := lt_trans zero_lt_one hx.1
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
      have hd_num : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (x - 1) ^ 1 * 1) x :=
        ((hasDerivAt_id x).sub_const 1).pow 2
      have hd_den : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have hq := hd_num.div hd_den (by positivity)
      have hsub := ((hd1.sub (hasDerivAt_id x)).add_const 1).sub hq
      refine hsub.congr_deriv ?_
      dsimp [χ']
      field_simp [hx0.ne']
      ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope χ χ' hlt hcont hderiv
    have hχ1 : χ 1 = 0 := by dsimp [χ]; norm_num
    have hdiv : 0 ≤ (χ h - χ 1) / (h - 1) := hslope ▸ hχ'_nonneg c hc.1
    rw [hχ1, sub_zero] at hdiv
    have hmul := mul_nonneg hdiv (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
    dsimp [χ] at hmul
    linarith
  · exact zero_le_mul_log_sub_add hh

/-! ### 2. 1D Infimal Convolution & Measure Helpers -/

private lemma restrict_Icc01_eq_self {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1) = 1) : μ.restrict (Set.Icc 0 1) = μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have h := measure_compl (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (measure_ne_top μ _)
    rw [measure_univ, hμ, tsub_self] at h
    exact h
  exact Measure.restrict_eq_self_of_ae_mem hae

private lemma integrable_of_continuousOn_Icc01 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1) = 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Integrable f μ := by
  rw [← restrict_Icc01_eq_self hμ]
  exact hf.integrableOn_compact isCompact_Icc

private lemma weighted_jensen_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1) = 1) {φ w : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc 0 1) φ) (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hw_cont : ContinuousOn w (Set.Icc 0 1)) (hw_nn : ∀ x ∈ Set.Icc 0 1, 0 ≤ w x)
    (hA : 0 < ∫ x, w x ∂μ) :
    let A := ∫ x, w x ∂μ
    let m := (∫ x, x * w x ∂μ) / A
    m ∈ Set.Icc (0 : ℝ) 1 ∧ A * φ m ≤ ∫ x, φ x * w x ∂μ := by
  intro A m
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← restrict_Icc01_eq_self hμ]
    exact ae_restrict_mem measurableSet_Icc
  let w0 : ℝ → ℝ≥0 := fun x => Real.toNNReal (if x ∈ Set.Icc 0 1 then w x else 0)
  have hw0_meas : Measurable w0 :=
    continuous_real_toNNReal.measurable.comp
      (hw_cont.measurable_piecewise continuousOn_const measurableSet_Icc)
  have hw0_eq : ∀ᵐ x ∂μ, (w0 x : ℝ) = w x := hae.mono fun x hx => by
    simp only [w0, if_pos hx, Real.coe_toNNReal _ (hw_nn x hx)]
  let ν₀ : Measure ℝ := μ.withDensity (fun x => (w0 x : ℝ≥0∞))
  let ν : Measure ℝ := (ENNReal.ofReal A)⁻¹ • ν₀
  have hν_univ : ν Set.univ = 1 := by
    have hlint : ∫⁻ x, (w0 x : ℝ≥0∞) ∂μ = ENNReal.ofReal A := by
      have hw_int : Integrable (fun x => (w0 x : ℝ)) μ :=
        (integrable_of_continuousOn_Icc01 hμ hw_cont).congr (hw0_eq.mono fun _ hx => hx.symm)
      have hnn : 0 ≤ᵐ[μ] fun x => (w0 x : ℝ) := ae_of_all _ fun x => NNReal.coe_nonneg _
      have h := ofReal_integral_eq_lintegral_ofReal hw_int hnn
      have hint_eq : ∫ x, (w0 x : ℝ) ∂μ = A := integral_congr_ae hw0_eq
      rw [hint_eq] at h
      simpa only [ENNReal.ofReal_coe_nnreal] using h.symm
    simp only [ν, Measure.coe_smul, Pi.smul_apply, smul_eq_mul, ν₀,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hlint]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have hnull : μ {x | x ∉ Set.Icc (0 : ℝ) 1} = 0 := by
      simpa [ae_iff] using hae
    have hν0 : ν₀ {x | x ∉ Set.Icc (0 : ℝ) 1} = 0 :=
      withDensity_absolutelyContinuous _ _ hnull
    dsimp [ν]
    rw [hν0, mul_zero]
  have hν_int : ∀ {u : ℝ → ℝ}, ContinuousOn u (Set.Icc 0 1) →
      Integrable u ν ∧ ∫ x, u x ∂ν = (∫ x, u x * w x ∂μ) / A := by
    intro u hu
    have hu_w_int : Integrable (fun x => w0 x • u x) μ := by
      refine (integrable_of_continuousOn_Icc01 hμ (hu.mul hw_cont)).congr ?_
      filter_upwards [hw0_eq] with x hx
      simp [NNReal.smul_def, hx, smul_eq_mul, mul_comm]
    have hu_ν0 : Integrable u ν₀ := (integrable_withDensity_iff_integrable_smul hw0_meas).mpr hu_w_int
    have hsmul_inv : (ENNReal.ofReal A)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hA).ne'
    have hu_ν : Integrable u ν := hu_ν0.smul_measure hsmul_inv
    refine ⟨hu_ν, ?_⟩
    rw [integral_smul_measure, integral_withDensity_eq_integral_smul hw0_meas,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hA.le]
    have heq : ∫ x, w0 x • u x ∂μ = ∫ x, u x * w x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hw0_eq] with x hx
      simp [NNReal.smul_def, hx, smul_eq_mul, mul_comm]
    rw [heq, smul_eq_mul, div_eq_inv_mul]
  obtain ⟨h_id_int, h_id_eq⟩ := hν_int continuousOn_id
  obtain ⟨h_φ_int, h_φ_eq⟩ := hν_int hcont
  have hm_eq : m = ∫ x, x ∂ν := h_id_eq.symm
  have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hm_eq]
    constructor
    · exact integral_nonneg_of_ae (hν_ae.mono fun _ hx => hx.1)
    · calc
        ∫ x, x ∂ν ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν :=
          integral_mono_ae h_id_int (integrable_const 1) (hν_ae.mono fun _ hx => hx.2)
        _ = 1 := by simp
  have hj := hconv.map_integral_le hcont isClosed_Icc hν_ae h_id_int h_φ_int
  rw [← hm_eq, h_φ_eq] at hj
  refine ⟨hm_mem, ?_⟩
  have := mul_le_mul_of_nonneg_left hj hA.le
  rwa [mul_div_cancel₀ _ hA.ne'] at this

private noncomputable def Q1 (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf ((fun z : ℝ => φ z + (1 / 2 : ℝ) * (y - z) ^ 2) '' Set.Icc 0 1)

private lemma Q1_le {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc 0 1)) (y : ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc 0 1) : Q1 φ y ≤ φ z + (1 / 2 : ℝ) * (y - z) ^ 2 := by
  have hcomp : IsCompact ((fun t : ℝ => φ t + (1 / 2 : ℝ) * (y - t) ^ 2) '' Set.Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn (hcont.add (by fun_prop))
  exact csInf_le hcomp.bddBelow ⟨z, hz, rfl⟩

private lemma Q1_attained {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc 0 1)) (y : ℝ) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1, Q1 φ y = φ z + (1 / 2 : ℝ) * (y - z) ^ 2 := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hc : ContinuousOn (fun t : ℝ => φ t + (1 / 2 : ℝ) * (y - t) ^ 2) (Set.Icc 0 1) :=
    hcont.add (by fun_prop)
  obtain ⟨z, hz, hz_min⟩ := isCompact_Icc.exists_isMinOn hne hc
  refine ⟨z, hz, le_antisymm (Q1_le hcont y hz) ?_⟩
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hz_min hw

private lemma Q1_continuousOn {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc 0 1)) :
    ContinuousOn (Q1 φ) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro y₁ hy1 ε hε
  refine ⟨ε, hε, fun y₂ hy2 hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  obtain ⟨z₂, hz2, hq2⟩ := Q1_attained hcont y₂
  obtain ⟨z₁, hz1, hq1⟩ := Q1_attained hcont y₁
  have hbound : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * (a - z) ^ 2 - (1 / 2 : ℝ) * (b - z) ^ 2 ≤ |a - b| := fun a ha b hb z hz => by
    have hfactor : (1 / 2 : ℝ) * (a - z) ^ 2 - (1 / 2 : ℝ) * (b - z) ^ 2 =
        (1 / 2 : ℝ) * (a - b) * (a + b - 2 * z) := by ring
    have habs_sum : |a + b - 2 * z| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hz.1, hz.2]
    calc
      (1 / 2 : ℝ) * (a - z) ^ 2 - (1 / 2 : ℝ) * (b - z) ^ 2
          = (1 / 2 : ℝ) * (a - b) * (a + b - 2 * z) := hfactor
      _ ≤ |(1 / 2 : ℝ) * (a - b) * (a + b - 2 * z)| := le_abs_self _
      _ = (1 / 2 : ℝ) * |a - b| * |a + b - 2 * z| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
      _ ≤ (1 / 2 : ℝ) * |a - b| * 2 :=
          mul_le_mul_of_nonneg_left habs_sum (by positivity)
      _ = |a - b| := by ring
  have h12 : Q1 φ y₁ - Q1 φ y₂ ≤ |y₁ - y₂| := by
    have hle := Q1_le hcont y₁ hz2
    rw [hq2]
    linarith [hbound y₁ hy1 y₂ hy2 z₂ hz2]
  have h21 : Q1 φ y₂ - Q1 φ y₁ ≤ |y₁ - y₂| := by
    have hle := Q1_le hcont y₂ hz1
    rw [hq1]
    have hb := hbound y₂ hy2 y₁ hy1 z₁ hz1
    rw [abs_sub_comm] at hb
    linarith
  rw [abs_sub_comm] at hdist
  rw [abs_lt]
  constructor <;> linarith

private lemma samson_1d_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1) = 1) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc 0 1) φ) (hcont : ContinuousOn φ (Set.Icc 0 1)) :
    ∫ x, Real.exp (-φ x) ∂μ ≤ Real.exp (-∫ y, Q1 φ y ∂μ) := by
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← restrict_Icc01_eq_self hμ]
    exact ae_restrict_mem measurableSet_Icc
  let Z : ℝ := ∫ x, Real.exp (-φ x) ∂μ
  have hcont_exp : ContinuousOn (fun x => Real.exp (-φ x)) (Set.Icc 0 1) :=
    (Real.continuous_exp.comp_continuousOn hcont.neg)
  have hint_exp : Integrable (fun x => Real.exp (-φ x)) μ :=
    integrable_of_continuousOn_Icc01 hμ hcont_exp
  have hZ_pos : 0 < Z := by
    obtain ⟨x_M, _, hx_M⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.exp (-φ x_M) ≤ Real.exp (-φ x) := fun x hx =>
      Real.exp_le_exp.mpr (neg_le_neg (hx_M hx))
    calc
      0 < Real.exp (-φ x_M) := Real.exp_pos _
      _ = ∫ _ : ℝ, Real.exp (-φ x_M) ∂μ := by simp
      _ ≤ Z := integral_mono_ae (integrable_const _) hint_exp (hae.mono hle)
  let g : ℝ → ℝ := fun x => Real.exp (-φ x) / Z
  have hg_pos : ∀ x, 0 < g x := fun x => div_pos (Real.exp_pos _) hZ_pos
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := hcont_exp.div_const Z
  have hg_int : Integrable g μ := hint_exp.div_const Z
  have hg_one : ∫ x, g x ∂μ = 1 := by
    change (∫ x, Real.exp (-φ x) / Z ∂μ) = 1
    rw [integral_div, div_self hZ_pos.ne']
  let wplus : ℝ → ℝ := fun x => max (g x - 1) 0
  let wminus : ℝ → ℝ := fun x => max (1 - g x) 0
  have hwplus_cont : ContinuousOn wplus (Set.Icc 0 1) :=
    (hg_cont.sub continuousOn_const).sup continuousOn_const
  have hwminus_cont : ContinuousOn wminus (Set.Icc 0 1) :=
    (continuousOn_const.sub hg_cont).sup continuousOn_const
  have hwplus_int : Integrable wplus μ := integrable_of_continuousOn_Icc01 hμ hwplus_cont
  have hwminus_int : Integrable wminus μ := integrable_of_continuousOn_Icc01 hμ hwminus_cont
  have hw_diff_eq : (fun x => wplus x - wminus x) = fun x => g x - 1 := by
    ext x; dsimp [wplus, wminus]
    rcases le_total (g x) 1 with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hA_eq : ∫ x, wplus x ∂μ = ∫ x, wminus x ∂μ := by
    have h0 : ∫ x, (wplus x - wminus x) ∂μ = 0 := by
      rw [hw_diff_eq, integral_sub hg_int (integrable_const 1), hg_one]
      simp
    rw [integral_sub hwplus_int hwminus_int] at h0
    linarith
  let A : ℝ := ∫ x, wplus x ∂μ
  have hA_nonneg : 0 ≤ A := integral_nonneg fun x => le_max_right _ _
  have hQ1_cont : ContinuousOn (Q1 φ) (Set.Icc 0 1) := Q1_continuousOn hcont
  have hQ1_int : Integrable (Q1 φ) μ := integrable_of_continuousOn_Icc01 hμ hQ1_cont
  have hφ_int : Integrable φ μ := integrable_of_continuousOn_Icc01 hμ hcont
  have hgφ_int : Integrable (fun x => g x * φ x) μ :=
    integrable_of_continuousOn_Icc01 hμ (hg_cont.mul hcont)
  have hlog_eq : ∀ x, Real.log (g x) = -φ x - Real.log Z := fun x => by
    dsimp [g]
    rw [Real.log_div (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp]
  change Z ≤ Real.exp (-∫ y, Q1 φ y ∂μ)
  rw [← Real.exp_log hZ_pos, Real.exp_le_exp]
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have hA_minus0 : ∫ x, wminus x ∂μ = 0 := by rw [← hA_eq]; exact hA0.symm
    have hwplus_ae : wplus =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => le_max_right _ _) hwplus_int).mp hA0.symm
    have hwminus_ae : wminus =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => le_max_right _ _) hwminus_int).mp hA_minus0
    have hg_ae : g =ᵐ[μ] fun _ => 1 := by
      filter_upwards [hwplus_ae, hwminus_ae] with x hxp hxm
      have h1 : g x - 1 ≤ 0 := by simpa [wplus] using hxp
      have h2 : 1 - g x ≤ 0 := by simpa [wminus] using hxm
      linarith
    have hφ_ae : (fun x => -φ x) =ᵐ[μ] fun _ => Real.log Z := by
      filter_upwards [hg_ae] with x hxg
      have := hlog_eq x
      rw [hxg, Real.log_one] at this
      linarith
    have hQ1_le_self : ∀ y ∈ Set.Icc (0 : ℝ) 1, Q1 φ y ≤ φ y := fun y hy => by
      have := Q1_le hcont y hy
      simpa using this
    calc
      Real.log Z = ∫ _ : ℝ, Real.log Z ∂μ := by simp
      _ = ∫ x, -φ x ∂μ := integral_congr_ae hφ_ae.symm
      _ = -∫ x, φ x ∂μ := integral_neg φ
      _ ≤ -∫ y, Q1 φ y ∂μ := neg_le_neg (integral_mono_ae hQ1_int hφ_int (hae.mono hQ1_le_self))
  · have hwplus_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ wplus x := fun x _ => le_max_right _ _
    obtain ⟨hm_mem, hm_jen⟩ := weighted_jensen_Icc hμ hconv hcont hwplus_cont hwplus_nn hA_pos
    let m : ℝ := (∫ x, x * wplus x ∂μ) / A
    have hm_mem' : m ∈ Set.Icc (0 : ℝ) 1 := hm_mem
    have hm_jen' : A * φ m ≤ ∫ x, φ x * wplus x ∂μ := hm_jen
    have hpt : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        Q1 φ y ≤ min (g y) 1 * φ y + wminus y * φ m + (if g y < 1 then (1 - g y) ^ 2 / 2 else 0) := by
      intro y hy
      by_cases hgy : g y < 1
      · have hg0 : 0 ≤ g y := (hg_pos y).le
        have h1g : 0 ≤ 1 - g y := by linarith
        let z : ℝ := g y * y + (1 - g y) * m
        have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [hy.1, hy.2, hm_mem'.1, hm_mem'.2]
        have hq := Q1_le hcont y hz_mem
        have hc := hconv.2 hy hm_mem' hg0 h1g (by ring)
        simp only [smul_eq_mul] at hc
        have hyz : (1 / 2 : ℝ) * (y - z) ^ 2 ≤ (1 - g y) ^ 2 / 2 := by
          have hdiff : y - z = (1 - g y) * (y - m) := by dsimp [z]; ring
          have hsq : (y - m) ^ 2 ≤ 1 := by
            have h1 : |y - m| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hm_mem'.1, hm_mem'.2]
            nlinarith [sq_abs (y - m), abs_nonneg (y - m)]
          rw [hdiff, mul_pow]
          nlinarith [sq_nonneg (1 - g y)]
        rw [if_pos hgy, min_eq_left hgy.le]
        have hwmin : wminus y = 1 - g y := max_eq_left h1g
        rw [hwmin]
        linarith
      · push Not at hgy
        have hq := Q1_le hcont y hy
        rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hq
        rw [if_neg (not_lt_of_ge hgy), min_eq_right hgy, one_mul]
        have hwmin : wminus y = 0 := max_eq_right (by linarith)
        rw [hwmin, zero_mul, add_zero, add_zero]
        exact hq
    let ent : ℝ → ℝ := fun x => g x * Real.log (g x) - g x + 1
    have hent_cont : ContinuousOn ent (Set.Icc 0 1) := by
      refine ContinuousOn.add (ContinuousOn.sub ?_ hg_cont) continuousOn_const
      refine hg_cont.mul (Real.continuousOn_log.comp hg_cont fun x _ => (hg_pos x).ne')
    have hent_int : Integrable ent μ := integrable_of_continuousOn_Icc01 hμ hent_cont
    have hpt_ent : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        Q1 φ y ≤ min (g y) 1 * φ y + wminus y * φ m + ent y := fun y hy =>
      (hpt y hy).trans (add_le_add le_rfl (lower_entropy_ineq (hg_pos y)))
    have hrhs_int1 : Integrable (fun y => min (g y) 1 * φ y) μ :=
      integrable_of_continuousOn_Icc01 hμ ((hg_cont.inf continuousOn_const).mul hcont)
    have hrhs_int2 : Integrable (fun y => wminus y * φ m) μ := hwminus_int.mul_const _
    have hrhs_12 : Integrable (fun y => min (g y) 1 * φ y + wminus y * φ m) μ :=
      hrhs_int1.add hrhs_int2
    have hrhs_int : Integrable (fun y => min (g y) 1 * φ y + wminus y * φ m + ent y) μ :=
      hrhs_12.add hent_int
    have hint_le := integral_mono_ae hQ1_int hrhs_int (hae.mono hpt_ent)
    rw [integral_add hrhs_12 hent_int, integral_add hrhs_int1 hrhs_int2] at hint_le
    have hw_sum : (fun x => min (g x) 1 * φ x + φ x * wplus x) = fun x => g x * φ x := by
      ext x
      dsimp [wplus]
      rcases le_total (g x) 1 with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
    have hent_eq : ∫ x, ent x ∂μ = -∫ x, g x * φ x ∂μ - Real.log Z := by
      have hfun : ent = fun x => -(g x * φ x) - Real.log Z * g x - g x + 1 := by
        ext x; dsimp [ent]; rw [hlog_eq x]; ring
      rw [hfun]; dsimp only
      have h1 : Integrable (fun x => -(g x * φ x)) μ := hgφ_int.neg
      have h2 : Integrable (fun x => Real.log Z * g x) μ := hg_int.const_mul _
      have h12 : Integrable (fun x => -(g x * φ x) - Real.log Z * g x) μ := h1.sub h2
      have h123 : Integrable (fun x => -(g x * φ x) - Real.log Z * g x - g x) μ := h12.sub hg_int
      rw [integral_add h123 (integrable_const 1),
        integral_sub h12 hg_int, integral_sub h1 h2, integral_neg,
        integral_const_mul, hg_one]
      simp
    have hm_term : ∫ y, wminus y * φ m ∂μ = A * φ m := by
      rw [integral_mul_const, ← hA_eq]
    have hφw_int : Integrable (fun x => φ x * wplus x) μ :=
      integrable_of_continuousOn_Icc01 hμ (hcont.mul hwplus_cont)
    have hsum_int : ∫ x, min (g x) 1 * φ x ∂μ + A * φ m ≤ ∫ x, g x * φ x ∂μ := by
      have hadd : ∫ x, min (g x) 1 * φ x ∂μ + A * φ m ≤
          ∫ x, min (g x) 1 * φ x ∂μ + ∫ x, φ x * wplus x ∂μ := add_le_add le_rfl hm_jen'
      have hcomb : ∫ x, min (g x) 1 * φ x ∂μ + ∫ x, φ x * wplus x ∂μ = ∫ x, g x * φ x ∂μ := by
        rw [← integral_add hrhs_int1 hφw_int]
        exact congrArg (fun u => ∫ x, u x ∂μ) hw_sum
      linarith
    rw [hm_term, hent_eq] at hint_le
    linarith

private lemma samson_1d_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1) = 1) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc 0 1) φ) (hcont : ContinuousOn φ (Set.Icc 0 1)) :
    ∫ x, Real.exp (Q1 φ x) ∂μ ≤ Real.exp (∫ y, φ y ∂μ) := by
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← restrict_Icc01_eq_self hμ]
    exact ae_restrict_mem measurableSet_Icc
  have hQ1_cont : ContinuousOn (Q1 φ) (Set.Icc 0 1) := Q1_continuousOn hcont
  let Z : ℝ := ∫ x, Real.exp (Q1 φ x) ∂μ
  have hcont_exp : ContinuousOn (fun x => Real.exp (Q1 φ x)) (Set.Icc 0 1) :=
    (Real.continuous_exp.comp_continuousOn hQ1_cont)
  have hint_exp : Integrable (fun x => Real.exp (Q1 φ x)) μ :=
    integrable_of_continuousOn_Icc01 hμ hcont_exp
  have hZ_pos : 0 < Z := by
    obtain ⟨x_m, _, hx_m⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hQ1_cont
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.exp (Q1 φ x_m) ≤ Real.exp (Q1 φ x) := fun x hx =>
      Real.exp_le_exp.mpr (hx_m hx)
    calc
      0 < Real.exp (Q1 φ x_m) := Real.exp_pos _
      _ = ∫ _ : ℝ, Real.exp (Q1 φ x_m) ∂μ := by simp
      _ ≤ Z := integral_mono_ae (integrable_const _) hint_exp (hae.mono hle)
  let g : ℝ → ℝ := fun x => Real.exp (Q1 φ x) / Z
  have hg_pos : ∀ x, 0 < g x := fun x => div_pos (Real.exp_pos _) hZ_pos
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := hcont_exp.div_const Z
  have hg_int : Integrable g μ := hint_exp.div_const Z
  have hg_one : ∫ x, g x ∂μ = 1 := by
    change (∫ x, Real.exp (Q1 φ x) / Z ∂μ) = 1
    rw [integral_div, div_self hZ_pos.ne']
  let wplus : ℝ → ℝ := fun x => max (g x - 1) 0
  let wminus : ℝ → ℝ := fun x => max (1 - g x) 0
  have hwplus_cont : ContinuousOn wplus (Set.Icc 0 1) :=
    (hg_cont.sub continuousOn_const).sup continuousOn_const
  have hwminus_cont : ContinuousOn wminus (Set.Icc 0 1) :=
    (continuousOn_const.sub hg_cont).sup continuousOn_const
  have hwplus_int : Integrable wplus μ := integrable_of_continuousOn_Icc01 hμ hwplus_cont
  have hwminus_int : Integrable wminus μ := integrable_of_continuousOn_Icc01 hμ hwminus_cont
  have hw_diff_eq : (fun x => wplus x - wminus x) = fun x => g x - 1 := by
    ext x; dsimp [wplus, wminus]
    rcases le_total (g x) 1 with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hA_eq : ∫ x, wplus x ∂μ = ∫ x, wminus x ∂μ := by
    have h0 : ∫ x, (wplus x - wminus x) ∂μ = 0 := by
      rw [hw_diff_eq, integral_sub hg_int (integrable_const 1), hg_one]
      simp
    rw [integral_sub hwplus_int hwminus_int] at h0
    linarith
  let A : ℝ := ∫ x, wminus x ∂μ
  have hA_nonneg : 0 ≤ A := integral_nonneg fun x => le_max_right _ _
  have hQ1_int : Integrable (Q1 φ) μ := integrable_of_continuousOn_Icc01 hμ hQ1_cont
  have hφ_int : Integrable φ μ := integrable_of_continuousOn_Icc01 hμ hcont
  have hgQ1_int : Integrable (fun x => g x * Q1 φ x) μ :=
    integrable_of_continuousOn_Icc01 hμ (hg_cont.mul hQ1_cont)
  have hlog_eq : ∀ x, Real.log (g x) = Q1 φ x - Real.log Z := fun x => by
    dsimp [g]
    rw [Real.log_div (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp]
  change Z ≤ Real.exp (∫ y, φ y ∂μ)
  rw [← Real.exp_log hZ_pos, Real.exp_le_exp]
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have hA_plus0 : ∫ x, wplus x ∂μ = 0 := by rw [hA_eq]; exact hA0.symm
    have hwplus_ae : wplus =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => le_max_right _ _) hwplus_int).mp hA_plus0
    have hwminus_ae : wminus =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => le_max_right _ _) hwminus_int).mp hA0.symm
    have hg_ae : g =ᵐ[μ] fun _ => 1 := by
      filter_upwards [hwplus_ae, hwminus_ae] with x hxp hxm
      have h1 : g x - 1 ≤ 0 := by simpa [wplus] using hxp
      have h2 : 1 - g x ≤ 0 := by simpa [wminus] using hxm
      linarith
    have hQ1_ae : Q1 φ =ᵐ[μ] fun _ => Real.log Z := by
      filter_upwards [hg_ae] with x hxg
      have := hlog_eq x
      rw [hxg, Real.log_one] at this
      linarith
    have hQ1_le_self : ∀ y ∈ Set.Icc (0 : ℝ) 1, Q1 φ y ≤ φ y := fun y hy => by
      have := Q1_le hcont y hy
      simpa using this
    calc
      Real.log Z = ∫ _ : ℝ, Real.log Z ∂μ := by simp
      _ = ∫ x, Q1 φ x ∂μ := integral_congr_ae hQ1_ae.symm
      _ ≤ ∫ y, φ y ∂μ := integral_mono_ae hQ1_int hφ_int (hae.mono hQ1_le_self)
  · have hwminus_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ wminus x := fun x _ => le_max_right _ _
    obtain ⟨hm_mem, hm_jen⟩ := weighted_jensen_Icc hμ hconv hcont hwminus_cont hwminus_nn hA_pos
    let m : ℝ := (∫ x, x * wminus x ∂μ) / A
    have hm_mem' : m ∈ Set.Icc (0 : ℝ) 1 := hm_mem
    have hm_jen' : A * φ m ≤ ∫ x, φ x * wminus x ∂μ := hm_jen
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        g x * Q1 φ x ≤ min (g x) 1 * φ x + wplus x * φ m +
          (if 1 < g x then (g x - 1) ^ 2 / (2 * g x) else 0) := by
      intro x hx
      by_cases hgx : 1 < g x
      · have hg_pos_x : 0 < g x := hg_pos x
        have hinv_pos : 0 ≤ (g x)⁻¹ := (inv_pos.mpr hg_pos_x).le
        have h1inv : 0 ≤ 1 - (g x)⁻¹ := by
          rw [sub_nonneg]
          exact inv_le_one_of_one_le₀ hgx.le
        let z : ℝ := (g x)⁻¹ * x + (1 - (g x)⁻¹) * m
        have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [hx.1, hx.2, hm_mem'.1, hm_mem'.2]
        have hq := Q1_le hcont x hz_mem
        have hc := hconv.2 hx hm_mem' hinv_pos h1inv (by ring)
        simp only [smul_eq_mul] at hc
        have hmul_q := mul_le_mul_of_nonneg_left hq hg_pos_x.le
        have hxz : g x * ((1 / 2 : ℝ) * (x - z) ^ 2) ≤ (g x - 1) ^ 2 / (2 * g x) := by
          have hdiff : x - z = (1 - (g x)⁻¹) * (x - m) := by dsimp [z]; ring
          have hsq : (x - m) ^ 2 ≤ 1 := by
            have h1 : |x - m| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hm_mem'.1, hm_mem'.2]
            nlinarith [sq_abs (x - m), abs_nonneg (x - m)]
          have heq : g x * ((1 / 2 : ℝ) * (x - z) ^ 2) =
              (g x - 1) ^ 2 / (2 * g x) * (x - m) ^ 2 := by
            rw [hdiff]; field_simp [hg_pos_x.ne']
          rw [heq]
          have hnn : 0 ≤ (g x - 1) ^ 2 / (2 * g x) := by positivity
          calc
            (g x - 1) ^ 2 / (2 * g x) * (x - m) ^ 2 ≤ (g x - 1) ^ 2 / (2 * g x) * 1 :=
              mul_le_mul_of_nonneg_left hsq hnn
            _ = (g x - 1) ^ 2 / (2 * g x) := mul_one _
        have hlin : g x * ((g x)⁻¹ * φ x + (1 - (g x)⁻¹) * φ m) = φ x + (g x - 1) * φ m := by
          field_simp [hg_pos_x.ne']
        have hwplus : wplus x = g x - 1 := max_eq_left (by linarith)
        rw [if_pos hgx, min_eq_right hgx.le, one_mul, hwplus]
        have hcomb : g x * φ z ≤ φ x + (g x - 1) * φ m := by
          calc
            g x * φ z ≤ g x * ((g x)⁻¹ * φ x + (1 - (g x)⁻¹) * φ m) :=
              mul_le_mul_of_nonneg_left hc hg_pos_x.le
            _ = φ x + (g x - 1) * φ m := hlin
        linarith [hmul_q, hcomb, hxz]
      · push Not at hgx
        have hq := Q1_le hcont x hx
        rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hq
        have hwplus : wplus x = 0 := max_eq_right (by linarith)
        rw [if_neg (not_lt_of_ge hgx), min_eq_left hgx, hwplus, zero_mul, add_zero, add_zero]
        exact mul_le_mul_of_nonneg_left hq (hg_pos x).le
    let ent : ℝ → ℝ := fun x => g x * Real.log (g x) - g x + 1
    have hent_cont : ContinuousOn ent (Set.Icc 0 1) := by
      refine ContinuousOn.add (ContinuousOn.sub ?_ hg_cont) continuousOn_const
      refine hg_cont.mul (Real.continuousOn_log.comp hg_cont fun x _ => (hg_pos x).ne')
    have hent_int : Integrable ent μ := integrable_of_continuousOn_Icc01 hμ hent_cont
    have hpt_ent : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        g x * Q1 φ x ≤ min (g x) 1 * φ x + wplus x * φ m + ent x := fun x hx =>
      (hpt x hx).trans (add_le_add le_rfl (upper_entropy_ineq (hg_pos x)))
    have hrhs_int1 : Integrable (fun x => min (g x) 1 * φ x) μ :=
      integrable_of_continuousOn_Icc01 hμ ((hg_cont.inf continuousOn_const).mul hcont)
    have hrhs_int2 : Integrable (fun x => wplus x * φ m) μ := hwplus_int.mul_const _
    have hrhs_12 : Integrable (fun x => min (g x) 1 * φ x + wplus x * φ m) μ :=
      hrhs_int1.add hrhs_int2
    have hrhs_int : Integrable (fun x => min (g x) 1 * φ x + wplus x * φ m + ent x) μ :=
      hrhs_12.add hent_int
    have hint_le := integral_mono_ae hgQ1_int hrhs_int (hae.mono hpt_ent)
    rw [integral_add hrhs_12 hent_int, integral_add hrhs_int1 hrhs_int2] at hint_le
    have hw_sum : (fun x => min (g x) 1 * φ x + φ x * wminus x) = φ := by
      ext x
      dsimp [wminus]
      rcases le_total (g x) 1 with h1 | h1
      · rw [min_eq_left h1, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_right (by linarith)]; ring
    have hent_eq : ∫ x, ent x ∂μ = ∫ x, g x * Q1 φ x ∂μ - Real.log Z := by
      have hfun : ent = fun x => g x * Q1 φ x - Real.log Z * g x - g x + 1 := by
        ext x; dsimp [ent]; rw [hlog_eq x]; ring
      rw [hfun]; dsimp only
      have h2 : Integrable (fun x => Real.log Z * g x) μ := hg_int.const_mul _
      have h12 : Integrable (fun x => g x * Q1 φ x - Real.log Z * g x) μ := hgQ1_int.sub h2
      have h123 : Integrable (fun x => g x * Q1 φ x - Real.log Z * g x - g x) μ := h12.sub hg_int
      rw [integral_add h123 (integrable_const 1),
        integral_sub h12 hg_int, integral_sub hgQ1_int h2,
        integral_const_mul, hg_one]
      simp
    have hm_term : ∫ x, wplus x * φ m ∂μ = A * φ m := by
      rw [integral_mul_const, hA_eq]
    have hφw_int : Integrable (fun x => φ x * wminus x) μ :=
      integrable_of_continuousOn_Icc01 hμ (hcont.mul hwminus_cont)
    have hsum_int : ∫ x, min (g x) 1 * φ x ∂μ + A * φ m ≤ ∫ x, φ x ∂μ := by
      have hadd : ∫ x, min (g x) 1 * φ x ∂μ + A * φ m ≤
          ∫ x, min (g x) 1 * φ x ∂μ + ∫ x, φ x * wminus x ∂μ := add_le_add le_rfl hm_jen'
      have hcomb : ∫ x, min (g x) 1 * φ x ∂μ + ∫ x, φ x * wminus x ∂μ = ∫ x, φ x ∂μ := by
        rw [← integral_add hrhs_int1 hφw_int]
        exact congrArg (fun u => ∫ x, u x ∂μ) hw_sum
      linarith
    rw [hm_term, hent_eq] at hint_le
    linarith

/-! ### 3. n-Dimensional Infimal Convolution & Inductive Proof -/

private def box (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc 0 1)

private lemma isCompact_box (n : ℕ) : IsCompact (box n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma isClosed_box (n : ℕ) : IsClosed (box n) :=
  (isCompact_box n).isClosed

private lemma measurableSet_box (n : ℕ) : MeasurableSet (box n) :=
  (isClosed_box n).measurableSet

private lemma convex_box (n : ℕ) : Convex ℝ (box n) :=
  convex_pi fun _ _ => convex_Icc 0 1

private lemma box_nonempty (n : ℕ) : (box n).Nonempty :=
  ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩

private lemma restrict_box_eq_self {n : ℕ} {P : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i, P i (Set.Icc 0 1) = 1) :
    (Measure.pi P).restrict (box n) = Measure.pi P := by
  have hpi : (Measure.pi P) (box n) = 1 := by
    rw [box, Measure.pi_pi]
    simp [hP]
  have hae : ∀ᵐ x ∂(Measure.pi P), x ∈ box n := by
    rw [ae_iff]
    have h := measure_compl (measurableSet_box n) (measure_ne_top (Measure.pi P) _)
    rw [measure_univ, hpi, tsub_self] at h
    exact h
  exact Measure.restrict_eq_self_of_ae_mem hae

private lemma integrable_of_continuousOn_box {n : ℕ} {P : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] (hP : ∀ i, P i (Set.Icc 0 1) = 1)
    {φ : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn φ (box n)) :
    Integrable φ (Measure.pi P) := by
  rw [← restrict_box_eq_self hP]
  exact hcont.integrableOn_compact (isCompact_box n)

private lemma ae_mem_box {n : ℕ} {P : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i, P i (Set.Icc 0 1) = 1) :
    ∀ᵐ x ∂(Measure.pi P), x ∈ box n := by
  rw [← restrict_box_eq_self hP]
  exact ae_restrict_mem (measurableSet_box n)

private noncomputable def Qn {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  sInf ((fun z : Fin n → ℝ => φ z + (1 / 2 : ℝ) * ∑ i : Fin n, (y i - z i) ^ 2) '' box n)

private lemma Qn_le {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn φ (box n))
    (y : Fin n → ℝ) {z : Fin n → ℝ} (hz : z ∈ box n) :
    Qn φ y ≤ φ z + (1 / 2 : ℝ) * ∑ i : Fin n, (y i - z i) ^ 2 := by
  have hcomp : IsCompact
      ((fun t : Fin n → ℝ => φ t + (1 / 2 : ℝ) * ∑ i : Fin n, (y i - t i) ^ 2) '' box n) :=
    (isCompact_box n).image_of_continuousOn (hcont.add (by fun_prop))
  exact csInf_le hcomp.bddBelow ⟨z, hz, rfl⟩

private lemma Qn_attained {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn φ (box n))
    (y : Fin n → ℝ) :
    ∃ z ∈ box n, Qn φ y = φ z + (1 / 2 : ℝ) * ∑ i : Fin n, (y i - z i) ^ 2 := by
  have hc : ContinuousOn
      (fun t : Fin n → ℝ => φ t + (1 / 2 : ℝ) * ∑ i : Fin n, (y i - t i) ^ 2) (box n) :=
    hcont.add (by fun_prop)
  obtain ⟨z, hz, hz_min⟩ := (isCompact_box n).exists_isMinOn (box_nonempty n) hc
  refine ⟨z, hz, le_antisymm (Qn_le hcont y hz) ?_⟩
  refine le_csInf ((box_nonempty n).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hz_min hw

private lemma Qn_continuousOn {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn φ (box n)) :
    ContinuousOn (Qn φ) (box n) := by
  rw [Metric.continuousOn_iff]
  intro y₁ hy1 ε hε
  refine ⟨ε / (n + 1 : ℝ), div_pos hε (by positivity), fun y₂ hy2 hdist => ?_⟩
  obtain ⟨z₂, hz2, hq2⟩ := Qn_attained hcont y₂
  obtain ⟨z₁, hz1, hq1⟩ := Qn_attained hcont y₁
  have hbound_coord : ∀ (a b : Fin n → ℝ) (ha : a ∈ box n) (hb : b ∈ box n)
      (z : Fin n → ℝ) (hz : z ∈ box n),
      (1 / 2 : ℝ) * ∑ i : Fin n, (a i - z i) ^ 2 -
        (1 / 2 : ℝ) * ∑ i : Fin n, (b i - z i) ^ 2 ≤ (n : ℝ) * dist a b := by
    intro a b ha hb z hz
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    calc
      ∑ i : Fin n, (1 / 2 : ℝ) * ((a i - z i) ^ 2 - (b i - z i) ^ 2)
          ≤ ∑ i : Fin n, dist a b := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hai := ha i (Set.mem_univ i)
            have hbi := hb i (Set.mem_univ i)
            have hzi := hz i (Set.mem_univ i)
            have hfac : (1 / 2 : ℝ) * ((a i - z i) ^ 2 - (b i - z i) ^ 2) =
                (1 / 2 : ℝ) * (a i - b i) * (a i + b i - 2 * z i) := by ring
            have hsum_le : |a i + b i - 2 * z i| ≤ 2 := by
              rw [abs_le]; constructor <;> linarith [hai.1, hai.2, hbi.1, hbi.2, hzi.1, hzi.2]
            have hdist_i : |a i - b i| ≤ dist a b := by
              rw [← Real.dist_eq]
              exact norm_le_pi_norm (a - b) i
            calc
              (1 / 2 : ℝ) * ((a i - z i) ^ 2 - (b i - z i) ^ 2)
                  = (1 / 2 : ℝ) * (a i - b i) * (a i + b i - 2 * z i) := hfac
              _ ≤ |(1 / 2 : ℝ) * (a i - b i) * (a i + b i - 2 * z i)| := le_abs_self _
              _ = (1 / 2 : ℝ) * |a i - b i| * |a i + b i - 2 * z i| := by
                  rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
              _ ≤ (1 / 2 : ℝ) * dist a b * 2 := by gcongr
              _ = dist a b := by ring
      _ = (n : ℝ) * dist a b := by simp [Finset.sum_const, nsmul_eq_mul]
  have h12 : Qn φ y₁ - Qn φ y₂ ≤ (n : ℝ) * dist y₁ y₂ := by
    have hle := Qn_le hcont y₁ hz2
    rw [hq2]
    linarith [hbound_coord y₁ y₂ hy1 hy2 z₂ hz2]
  have h21 : Qn φ y₂ - Qn φ y₁ ≤ (n : ℝ) * dist y₁ y₂ := by
    have hle := Qn_le hcont y₂ hz1
    rw [hq1]
    have hb := hbound_coord y₂ y₁ hy2 hy1 z₁ hz1
    rw [dist_comm] at hb
    linarith
  have hnd : (n : ℝ) * dist y₁ y₂ < ε := by
    rw [dist_comm] at hdist
    calc
      (n : ℝ) * dist y₁ y₂ ≤ (n : ℝ) * (ε / (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg n)
      _ < (n + 1 : ℝ) * (ε / (n + 1 : ℝ)) := by
        refine mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
      _ = ε := by field_simp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma insertNth_zero_mem_box {n : ℕ} {x₀ : ℝ} {x' : Fin n → ℝ} :
    Fin.insertNth 0 x₀ x' ∈ box (n + 1) ↔ x₀ ∈ Set.Icc (0 : ℝ) 1 ∧ x' ∈ box n := by
  constructor
  · intro hx
    refine ⟨hx 0 (Set.mem_univ 0), fun j _ => ?_⟩
    simpa using hx j.succ (Set.mem_univ _)
  · rintro ⟨hx0, hx'⟩ i _
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx0
    · simpa using hx' j (Set.mem_univ j)

private lemma insertNth_zero_linear {n : ℕ} (a b x₁ x₂ : ℝ) (y₁ y₂ : Fin n → ℝ) :
    Fin.insertNth 0 (a * x₁ + b * x₂) (a • y₁ + b • y₂) =
      a • Fin.insertNth 0 x₁ y₁ + b • Fin.insertNth 0 x₂ y₂ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private lemma sq_convex_comb (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have h : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc
      a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
          = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (u - v) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

private lemma Qn_slice_convex {n : ℕ} {φ : (Fin (n + 1) → ℝ) → ℝ}
    (hconv : ConvexOn ℝ (box (n + 1)) φ) (hcont : ContinuousOn φ (box (n + 1)))
    {x₁ x₂ : ℝ} (hx1 : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx2 : x₂ ∈ Set.Icc (0 : ℝ) 1)
    {y₁ y₂ : Fin n → ℝ} (_hy1 : y₁ ∈ box n) (_hy2 : y₂ ∈ box n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Qn (fun z' => φ (Fin.insertNth 0 (a * x₁ + b * x₂) z')) (a • y₁ + b • y₂) ≤
      a * Qn (fun z' => φ (Fin.insertNth 0 x₁ z')) y₁ +
        b * Qn (fun z' => φ (Fin.insertNth 0 x₂ z')) y₂ := by
  have hcont_fn : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun z' => φ (Fin.insertNth 0 x z')) (box n) := fun x hx =>
    hcont.comp (by fun_prop) fun z' hz' => insertNth_zero_mem_box.mpr ⟨hx, hz'⟩
  obtain ⟨z₁, hz1, hq1⟩ := Qn_attained (hcont_fn x₁ hx1) y₁
  obtain ⟨z₂, hz2, hq2⟩ := Qn_attained (hcont_fn x₂ hx2) y₂
  have hx_comb : a * x₁ + b * x₂ ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx1 hx2 ha hb hab
  have hz_comb : a • z₁ + b • z₂ ∈ box n := (convex_box n) hz1 hz2 ha hb hab
  have hle := Qn_le (hcont_fn _ hx_comb) (a • y₁ + b • y₂) hz_comb
  have hφ_c := hconv.2 (insertNth_zero_mem_box.mpr ⟨hx1, hz1⟩)
    (insertNth_zero_mem_box.mpr ⟨hx2, hz2⟩) ha hb hab
  simp only [smul_eq_mul] at hφ_c
  rw [← insertNth_zero_linear] at hφ_c
  have hsq : ∑ i : Fin n, ((a • y₁ + b • y₂) i - (a • z₁ + b • z₂) i) ^ 2 ≤
      a * ∑ i : Fin n, (y₁ i - z₁ i) ^ 2 + b * ∑ i : Fin n, (y₂ i - z₂ i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiff : (a • y₁ + b • y₂) i - (a • z₁ + b • z₂) i =
        a * (y₁ i - z₁ i) + b * (y₂ i - z₂ i) := by simp; ring
    rw [hdiff]
    exact sq_convex_comb a b _ _ ha hb hab
  rw [hq1, hq2]
  linarith

private lemma Qn_convexOn {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hconv : ConvexOn ℝ (box n) φ) (hcont : ContinuousOn φ (box n)) :
    ConvexOn ℝ (box n) (Qn φ) := by
  refine ⟨convex_box n, fun y₁ hy1 y₂ hy2 a b ha hb hab => ?_⟩
  obtain ⟨z₁, hz1, hq1⟩ := Qn_attained hcont y₁
  obtain ⟨z₂, hz2, hq2⟩ := Qn_attained hcont y₂
  have hz_comb : a • z₁ + b • z₂ ∈ box n := (convex_box n) hz1 hz2 ha hb hab
  have hle := Qn_le hcont (a • y₁ + b • y₂) hz_comb
  have hφ_c := hconv.2 hz1 hz2 ha hb hab
  simp only [smul_eq_mul] at hφ_c ⊢
  have hsq : ∑ i : Fin n, ((a • y₁ + b • y₂) i - (a • z₁ + b • z₂) i) ^ 2 ≤
      a * ∑ i : Fin n, (y₁ i - z₁ i) ^ 2 + b * ∑ i : Fin n, (y₂ i - z₂ i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiff : (a • y₁ + b • y₂) i - (a • z₁ + b • z₂) i =
        a * (y₁ i - z₁ i) + b * (y₂ i - z₂ i) := by simp; ring
    rw [hdiff]
    exact sq_convex_comb a b _ _ ha hb hab
  rw [hq1, hq2]
  linarith

private lemma Qn_slice_unif_bound {n : ℕ} {φ : (Fin (n + 1) → ℝ) → ℝ}
    (hcont : ContinuousOn φ (box (n + 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, dist x₁ x₂ < δ →
      ∀ y' ∈ box n,
        |Qn (fun z' => φ (Fin.insertNth 0 x₁ z')) y' -
          Qn (fun z' => φ (Fin.insertNth 0 x₂ z')) y'| ≤ ε := by
  have hunif := (isCompact_box (n + 1)).uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, hδ_unif⟩ := hunif ε hε
  refine ⟨δ, hδ, fun x₁ hx1 x₂ hx2 hx_dist y' _ => ?_⟩
  have hcont_fn : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun z' => φ (Fin.insertNth 0 x z')) (box n) := fun x hx =>
    hcont.comp (by fun_prop) fun z' hz' => insertNth_zero_mem_box.mpr ⟨hx, hz'⟩
  obtain ⟨z₂, hz2, hq2⟩ := Qn_attained (hcont_fn x₂ hx2) y'
  obtain ⟨z₁, hz1, hq1⟩ := Qn_attained (hcont_fn x₁ hx1) y'
  have h_unif_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, dist x y < δ →
      ∀ z ∈ box n, |φ (Fin.insertNth 0 x z) - φ (Fin.insertNth 0 y z)| < ε := by
    intro x hx y hy hxy z hz
    have hdist_ins : dist (Fin.insertNth 0 x z : Fin (n + 1) → ℝ) (Fin.insertNth 0 y z) < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      refine Fin.cases (by simpa using hxy) (fun j => by simpa using hδ) i
    simpa [Real.dist_eq] using hδ_unif (Fin.insertNth 0 x z) (insertNth_zero_mem_box.mpr ⟨hx, hz⟩)
      (Fin.insertNth 0 y z) (insertNth_zero_mem_box.mpr ⟨hy, hz⟩) hdist_ins
  have h12 : Qn (fun z' => φ (Fin.insertNth 0 x₁ z')) y' -
      Qn (fun z' => φ (Fin.insertNth 0 x₂ z')) y' ≤ ε := by
    have hle := Qn_le (hcont_fn x₁ hx1) y' hz2
    have hpt := h_unif_pt x₁ hx1 x₂ hx2 hx_dist z₂ hz2
    rw [hq2]
    linarith [(abs_lt.mp hpt).2]
  have h21 : Qn (fun z' => φ (Fin.insertNth 0 x₂ z')) y' -
      Qn (fun z' => φ (Fin.insertNth 0 x₁ z')) y' ≤ ε := by
    have hle := Qn_le (hcont_fn x₂ hx2) y' hz1
    have hpt := h_unif_pt x₂ hx2 x₁ hx1 (by rwa [dist_comm]) z₁ hz1
    rw [hq1]
    linarith [(abs_lt.mp hpt).2]
  exact abs_le.mpr ⟨by linarith, h12⟩

private lemma Qn_slice_continuousOn_fst {n : ℕ} {φ : (Fin (n + 1) → ℝ) → ℝ}
    (hcont : ContinuousOn φ (box (n + 1))) {y' : Fin n → ℝ} (hy' : y' ∈ box n) :
    ContinuousOn (fun x₀ => Qn (fun z' => φ (Fin.insertNth 0 x₀ z')) y') (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro x₁ hx1 ε hε
  obtain ⟨δ, hδ, hbound⟩ := Qn_slice_unif_bound hcont (half_pos hε)
  refine ⟨δ, hδ, fun x₂ hx2 hx_dist => ?_⟩
  rw [Real.dist_eq]
  have hle := hbound x₂ hx2 x₁ hx1 hx_dist y' hy'
  linarith

private lemma Qn_succ_eq {n : ℕ} {φ : (Fin (n + 1) → ℝ) → ℝ}
    (hcont : ContinuousOn φ (box (n + 1))) {y₀ : ℝ} {y' : Fin n → ℝ} (hy' : y' ∈ box n) :
    Qn φ (Fin.insertNth 0 y₀ y') =
      Q1 (fun z₀ => Qn (fun z' => φ (Fin.insertNth 0 z₀ z')) y') y₀ := by
  have hcont_fn : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun z' => φ (Fin.insertNth 0 x z')) (box n) := fun x hx =>
    hcont.comp (by fun_prop) fun z' hz' => insertNth_zero_mem_box.mpr ⟨hx, hz'⟩
  have hslice_cont : ContinuousOn (fun z₀ => Qn (fun z' => φ (Fin.insertNth 0 z₀ z')) y')
      (Set.Icc 0 1) := Qn_slice_continuousOn_fst hcont hy'
  apply le_antisymm
  · obtain ⟨z₀, hz₀, hq1⟩ := Q1_attained hslice_cont y₀
    obtain ⟨z', hz', hqn⟩ := Qn_attained (hcont_fn z₀ hz₀) y'
    have hle := Qn_le hcont (Fin.insertNth 0 y₀ y') (insertNth_zero_mem_box.mpr ⟨hz₀, hz'⟩)
    rw [hq1, hqn]
    have hsum_eq : ∑ i : Fin (n + 1), (Fin.insertNth 0 y₀ y' i - Fin.insertNth 0 z₀ z' i) ^ 2 =
        (y₀ - z₀) ^ 2 + ∑ j : Fin n, (y' j - z' j) ^ 2 := by
      rw [Fin.sum_univ_succ]; simp
    rw [hsum_eq] at hle
    linarith
  · obtain ⟨z, hz, hq⟩ := Qn_attained hcont (Fin.insertNth 0 y₀ y')
    let z₀ : ℝ := z 0
    let z' : Fin n → ℝ := fun j => z j.succ
    have hz_eq : Fin.insertNth 0 z₀ z' = z := by
      ext i; refine Fin.cases (by simp [z₀]) (fun j => by simp [z']) i
    have hz_in : Fin.insertNth 0 z₀ z' ∈ box (n + 1) := hz_eq.symm ▸ hz
    have hz_mem := insertNth_zero_mem_box.mp hz_in
    have hle1 := Q1_le hslice_cont y₀ hz_mem.1
    have hle2 := Qn_le (hcont_fn z₀ hz_mem.1) y' hz_mem.2
    have hsum_eq : ∑ i : Fin (n + 1), ((Fin.insertNth (α := fun _ => ℝ) 0 y₀ y') i - z i) ^ 2 =
        (y₀ - z₀) ^ 2 + ∑ j : Fin n, (y' j - z' j) ^ 2 := by
      rw [← hz_eq, Fin.sum_univ_succ]; simp [z₀, z']
    rw [hz_eq] at hle2
    rw [hq, hsum_eq]
    linarith

private lemma samson_nd_lower : ∀ (n : ℕ) (P : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (_hP : ∀ i, P i (Set.Icc 0 1) = 1)
    (φ : (Fin n → ℝ) → ℝ),
    ConvexOn ℝ (box n) φ → ContinuousOn φ (box n) →
    ∫ x, Real.exp (-φ x) ∂(Measure.pi P) ≤ Real.exp (-∫ y, Qn φ y ∂(Measure.pi P))
  | 0, P, _, _, φ, _, hcont => by
    have hq_le : Qn φ 0 ≤ φ 0 := by
      have h0 : (0 : Fin 0 → ℝ) ∈ box 0 := fun i _ => Fin.elim0 i
      have := Qn_le hcont 0 h0
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero] using this
    have huniv : ∫ x, Real.exp (-φ x) ∂(Measure.pi P) = Real.exp (-φ 0) := by
      have hfn : (fun x : Fin 0 → ℝ => Real.exp (-φ x)) = fun _ => Real.exp (-φ 0) := by
        ext x; rw [Subsingleton.elim x 0]
      rw [hfn, integral_const, measureReal_def, Measure.pi_univ, Finset.univ_eq_empty,
        Finset.prod_empty, ENNReal.toReal_one, one_smul]
    have hq_int : ∫ y, Qn φ y ∂(Measure.pi P) = Qn φ 0 := by
      have hfn : (fun y : Fin 0 → ℝ => Qn φ y) = fun _ => Qn φ 0 := by
        ext y; rw [Subsingleton.elim y 0]
      rw [hfn, integral_const, measureReal_def, Measure.pi_univ, Finset.univ_eq_empty,
        Finset.prod_empty, ENNReal.toReal_one, one_smul]
    rw [huniv, hq_int, Real.exp_le_exp]
    exact neg_le_neg hq_le
  | n + 1, P, _, hP, φ, hconv, hcont => by
    let P' : Fin n → Measure ℝ := fun j => P j.succ
    have hP' : ∀ j, P' j (Set.Icc 0 1) = 1 := fun j => hP j.succ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi P) ((P 0).prod (Measure.pi P')) :=
      measurePreserving_piFinSuccAbove P 0
    have hexp_int : Integrable (fun x => Real.exp (-φ x)) (Measure.pi P) :=
      integrable_of_continuousOn_box hP (Real.continuous_exp.comp_continuousOn hcont.neg)
    have hQn_int : Integrable (Qn φ) (Measure.pi P) :=
      integrable_of_continuousOn_box hP (Qn_continuousOn hcont)
    have hexp_prod_int : Integrable (fun z : ℝ × (Fin n → ℝ) => Real.exp (-φ (e.symm z)))
        ((P 0).prod (Measure.pi P')) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hexp_int
    have hQn_prod_int : Integrable (fun z : ℝ × (Fin n → ℝ) => Qn φ (e.symm z))
        ((P 0).prod (Measure.pi P')) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hQn_int
    have h1_eq : ∫ x, Real.exp (-φ x) ∂(Measure.pi P) =
        ∫ x₀, ∫ x', Real.exp (-φ (Fin.insertNth 0 x₀ x')) ∂(Measure.pi P') ∂(P 0) := by
      rw [← hmp.symm.integral_comp' (fun x => Real.exp (-φ x))]
      exact integral_prod _ hexp_prod_int
    let ψ : ℝ → ℝ := fun x₀ => ∫ y', Qn (fun z' => φ (Fin.insertNth 0 x₀ z')) y' ∂(Measure.pi P')
    have hψ_ih : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
        ∫ x', Real.exp (-φ (Fin.insertNth 0 x₀ x')) ∂(Measure.pi P') ≤ Real.exp (-ψ x₀) := by
      intro x₀ hx₀
      let φₓ : (Fin n → ℝ) → ℝ := fun z' => φ (Fin.insertNth 0 x₀ z')
      have hconv_x : ConvexOn ℝ (box n) φₓ := by
        refine ⟨convex_box n, fun z₁ hz1 z₂ hz2 a b ha hb hab => ?_⟩
        have h_eq : a * x₀ + b * x₀ = x₀ := by rw [← add_mul, hab, one_mul]
        have hlin := insertNth_zero_linear a b x₀ x₀ z₁ z₂
        rw [h_eq] at hlin
        dsimp [φₓ]
        rw [hlin]
        exact hconv.2 (insertNth_zero_mem_box.mpr ⟨hx₀, hz1⟩)
          (insertNth_zero_mem_box.mpr ⟨hx₀, hz2⟩) ha hb hab
      have hcont_x : ContinuousOn φₓ (box n) :=
        hcont.comp (by fun_prop) fun z' hz' => insertNth_zero_mem_box.mpr ⟨hx₀, hz'⟩
      exact samson_nd_lower n P' hP' φₓ hconv_x hcont_x
    have hψ_conv : ConvexOn ℝ (Set.Icc 0 1) ψ := by
      refine ⟨convex_Icc 0 1, fun x₁ hx1 x₂ hx2 a b ha hb hab => ?_⟩
      have hcont_1 : ContinuousOn (fun y' => Qn (fun z' => φ (Fin.insertNth 0 x₁ z')) y') (box n) :=
        Qn_continuousOn (hcont.comp (by fun_prop) fun z' hz' => insertNth_zero_mem_box.mpr ⟨hx1, hz'⟩)
      have hcont_2 : ContinuousOn (fun y' => Qn (fun z' => φ (Fin.insertNth 0 x₂ z')) y') (box n) :=
        Qn_continuousOn (hcont.comp (by fun_prop) fun z' hz' => insertNth_zero_mem_box.mpr ⟨hx2, hz'⟩)
      have hx_c : a * x₁ + b * x₂ ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx1 hx2 ha hb hab
      have hcont_c : ContinuousOn (fun y' => Qn (fun z' => φ (Fin.insertNth 0 (a * x₁ + b * x₂) z')) y')
          (box n) :=
        Qn_continuousOn (hcont.comp (by fun_prop) fun z' hz' => insertNth_zero_mem_box.mpr ⟨hx_c, hz'⟩)
      have hint1 := integrable_of_continuousOn_box hP' hcont_1
      have hint2 := integrable_of_continuousOn_box hP' hcont_2
      have hintc := integrable_of_continuousOn_box hP' hcont_c
      have hpt : ∀ y' ∈ box n,
          Qn (fun z' => φ (Fin.insertNth 0 (a * x₁ + b * x₂) z')) y' ≤
            a * Qn (fun z' => φ (Fin.insertNth 0 x₁ z')) y' +
              b * Qn (fun z' => φ (Fin.insertNth 0 x₂ z')) y' := fun y' hy' => by
        have hsc := Qn_slice_convex hconv hcont hx1 hx2 hy' hy' ha hb hab
        have hy_eq : a • y' + b • y' = y' := by rw [← add_smul, hab, one_smul]
        rwa [hy_eq] at hsc
      have hsum_int : Integrable (fun y' => a * Qn (fun z' => φ (Fin.insertNth 0 x₁ z')) y' +
          b * Qn (fun z' => φ (Fin.insertNth 0 x₂ z')) y') (Measure.pi P') :=
        (hint1.const_mul a).add (hint2.const_mul b)
      have hle := integral_mono_ae hintc hsum_int ((ae_mem_box hP').mono hpt)
      rw [integral_add (hint1.const_mul a) (hint2.const_mul b),
        integral_const_mul, integral_const_mul] at hle
      exact hle
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
      rw [Metric.continuousOn_iff]
      intro x₁ hx1 ε hε
      obtain ⟨δ, hδ, hbound⟩ := Qn_slice_unif_bound hcont (half_pos hε)
      refine ⟨δ, hδ, fun x₂ hx2 hx_dist => ?_⟩
      have hcont_fn : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          ContinuousOn (fun y' => Qn (fun z' => φ (Fin.insertNth 0 x z')) y') (box n) :=
        fun x hx => Qn_continuousOn
          (hcont.comp (by fun_prop) fun z' hz' => insertNth_zero_mem_box.mpr ⟨hx, hz'⟩)
      have hint1 := integrable_of_continuousOn_box hP' (hcont_fn x₁ hx1)
      have hint2 := integrable_of_continuousOn_box hP' (hcont_fn x₂ hx2)
      rw [Real.dist_eq]
      calc
        |ψ x₂ - ψ x₁| = |∫ y', (Qn (fun z' => φ (Fin.insertNth 0 x₂ z')) y' -
            Qn (fun z' => φ (Fin.insertNth 0 x₁ z')) y') ∂(Measure.pi P')| := by
          dsimp [ψ]; rw [← integral_sub hint2 hint1]
        _ ≤ ∫ y', |Qn (fun z' => φ (Fin.insertNth 0 x₂ z')) y' -
            Qn (fun z' => φ (Fin.insertNth 0 x₁ z')) y'| ∂(Measure.pi P') :=
          abs_integral_le_integral_abs
        _ ≤ ∫ _ : Fin n → ℝ, ε / 2 ∂(Measure.pi P') := by
          refine integral_mono_ae (hint2.sub hint1).abs (integrable_const _) ?_
          exact (ae_mem_box hP').mono fun y' hy' => hbound x₂ hx2 x₁ hx1 hx_dist y' hy'
        _ = ε / 2 := by simp
        _ < ε := half_lt_self hε
    have hae0 : ∀ᵐ x₀ ∂(P 0), x₀ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← restrict_Icc01_eq_self (hP 0)]
      exact ae_restrict_mem measurableSet_Icc
    have h_outer1 : Integrable (fun x₀ => ∫ x', Real.exp (-φ (Fin.insertNth 0 x₀ x')) ∂(Measure.pi P')) (P 0) :=
      hexp_prod_int.integral_prod_left
    have h_outer2 : Integrable (fun x₀ => Real.exp (-ψ x₀)) (P 0) :=
      integrable_of_continuousOn_Icc01 (hP 0) (Real.continuous_exp.comp_continuousOn hψ_cont.neg)
    have h_1d := samson_1d_lower (hP 0) hψ_conv hψ_cont
    have h_step1 : ∫ x, Real.exp (-φ x) ∂(Measure.pi P) ≤ Real.exp (-∫ y₀, Q1 ψ y₀ ∂(P 0)) := by
      calc
        ∫ x, Real.exp (-φ x) ∂(Measure.pi P)
            = ∫ x₀, ∫ x', Real.exp (-φ (Fin.insertNth 0 x₀ x')) ∂(Measure.pi P') ∂(P 0) := h1_eq
        _ ≤ ∫ x₀, Real.exp (-ψ x₀) ∂(P 0) :=
            integral_mono_ae h_outer1 h_outer2 (hae0.mono hψ_ih)
        _ ≤ Real.exp (-∫ y₀, Q1 ψ y₀ ∂(P 0)) := h_1d
    have hQn_eq : ∫ y, Qn φ y ∂(Measure.pi P) =
        ∫ y₀, ∫ y', Qn φ (Fin.insertNth 0 y₀ y') ∂(Measure.pi P') ∂(P 0) := by
      rw [← hmp.symm.integral_comp' (Qn φ)]
      exact integral_prod _ hQn_prod_int
    have h_ineq_int : ∫ y, Qn φ y ∂(Measure.pi P) ≤ ∫ y₀, Q1 ψ y₀ ∂(P 0) := by
      rw [hQn_eq]
      refine integral_mono_ae hQn_prod_int.integral_prod_left
        (integrable_of_continuousOn_Icc01 (hP 0) (Q1_continuousOn hψ_cont)) ?_
      refine hae0.mono fun y₀ hy0 => ?_
      have hpt_y0 : ∀ z₀ ∈ Set.Icc (0 : ℝ) 1,
          ∫ y', Qn φ (Fin.insertNth 0 y₀ y') ∂(Measure.pi P') ≤ ψ z₀ + (1 / 2 : ℝ) * (y₀ - z₀) ^ 2 := by
        intro z₀ hz0
        have hcont_left : ContinuousOn (fun y' => Qn φ (Fin.insertNth 0 y₀ y')) (box n) :=
          (Qn_continuousOn hcont).comp (by fun_prop) fun y' hy' => insertNth_zero_mem_box.mpr ⟨hy0, hy'⟩
        have hcont_right : ContinuousOn
            (fun y' => Qn (fun z' => φ (Fin.insertNth 0 z₀ z')) y' + (1 / 2 : ℝ) * (y₀ - z₀) ^ 2) (box n) :=
          (Qn_continuousOn (hcont.comp (by fun_prop) fun z' hz' =>
            insertNth_zero_mem_box.mpr ⟨hz0, hz'⟩)).add continuousOn_const
        have hint_left := integrable_of_continuousOn_box hP' hcont_left
        have hint_right := integrable_of_continuousOn_box hP' hcont_right
        have hpt_y' : ∀ y' ∈ box n, Qn φ (Fin.insertNth 0 y₀ y') ≤
            Qn (fun z' => φ (Fin.insertNth 0 z₀ z')) y' + (1 / 2 : ℝ) * (y₀ - z₀) ^ 2 := by
          intro y' hy'
          rw [Qn_succ_eq hcont hy']
          exact Q1_le (Qn_slice_continuousOn_fst hcont hy') y₀ hz0
        calc
          ∫ y', Qn φ (Fin.insertNth 0 y₀ y') ∂(Measure.pi P')
              ≤ ∫ y', (Qn (fun z' => φ (Fin.insertNth 0 z₀ z')) y' + (1 / 2 : ℝ) * (y₀ - z₀) ^ 2)
                  ∂(Measure.pi P') := integral_mono_ae hint_left hint_right ((ae_mem_box hP').mono hpt_y')
          _ = ψ z₀ + (1 / 2 : ℝ) * (y₀ - z₀) ^ 2 := by
              have hq_int : Integrable (fun y' => Qn (fun z' => φ (Fin.insertNth 0 z₀ z')) y')
                  (Measure.pi P') :=
                integrable_of_continuousOn_box hP'
                  (Qn_continuousOn (hcont.comp (by fun_prop) fun z' hz' =>
                    insertNth_zero_mem_box.mpr ⟨hz0, hz'⟩))
              rw [integral_add hq_int (integrable_const _)]
              simp [ψ]
      have hcomp_set : IsCompact ((fun z : ℝ => ψ z + (1 / 2 : ℝ) * (y₀ - z) ^ 2) '' Set.Icc 0 1) :=
        isCompact_Icc.image_of_continuousOn (hψ_cont.add (by fun_prop))
      refine le_csInf (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) ?_
      rintro _ ⟨z₀, hz0, rfl⟩
      exact hpt_y0 z₀ hz0
    exact h_step1.trans (Real.exp_le_exp.mpr (neg_le_neg h_ineq_int))

private lemma samson_nd_upper : ∀ (n : ℕ) (P : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (_hP : ∀ i, P i (Set.Icc 0 1) = 1)
    (φ : (Fin n → ℝ) → ℝ),
    ConvexOn ℝ (box n) φ → ContinuousOn φ (box n) →
    ∫ x, Real.exp (Qn φ x) ∂(Measure.pi P) ≤ Real.exp (∫ y, φ y ∂(Measure.pi P))
  | 0, P, _, _, φ, _, hcont => by
    have hq_le : Qn φ 0 ≤ φ 0 := by
      have h0 : (0 : Fin 0 → ℝ) ∈ box 0 := fun i _ => Fin.elim0 i
      have := Qn_le hcont 0 h0
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero] using this
    have hq_int : ∫ x, Real.exp (Qn φ x) ∂(Measure.pi P) = Real.exp (Qn φ 0) := by
      have hfn : (fun x : Fin 0 → ℝ => Real.exp (Qn φ x)) = fun _ => Real.exp (Qn φ 0) := by
        ext x; rw [Subsingleton.elim x 0]
      rw [hfn, integral_const, measureReal_def, Measure.pi_univ, Finset.univ_eq_empty,
        Finset.prod_empty, ENNReal.toReal_one, one_smul]
    have hφ_int : ∫ y, φ y ∂(Measure.pi P) = φ 0 := by
      have hfn : (fun y : Fin 0 → ℝ => φ y) = fun _ => φ 0 := by
        ext y; rw [Subsingleton.elim y 0]
      rw [hfn, integral_const, measureReal_def, Measure.pi_univ, Finset.univ_eq_empty,
        Finset.prod_empty, ENNReal.toReal_one, one_smul]
    rw [hq_int, hφ_int, Real.exp_le_exp]
    exact hq_le
  | n + 1, P, _, hP, φ, hconv, hcont => by
    let P' : Fin n → Measure ℝ := fun j => P j.succ
    have hP' : ∀ j, P' j (Set.Icc 0 1) = 1 := fun j => hP j.succ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi P) ((P 0).prod (Measure.pi P')) :=
      measurePreserving_piFinSuccAbove P 0
    have hQn_cont : ContinuousOn (Qn φ) (box (n + 1)) := Qn_continuousOn hcont
    have hexp_int : Integrable (fun x => Real.exp (Qn φ x)) (Measure.pi P) :=
      integrable_of_continuousOn_box hP (Real.continuous_exp.comp_continuousOn hQn_cont)
    have hφ_int : Integrable φ (Measure.pi P) := integrable_of_continuousOn_box hP hcont
    have hexp_prod_int : Integrable (fun z : ℝ × (Fin n → ℝ) => Real.exp (Qn φ (e.symm z)))
        ((P 0).prod (Measure.pi P')) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hexp_int
    have hφ_prod_int : Integrable (fun z : ℝ × (Fin n → ℝ) => φ (e.symm z))
        ((P 0).prod (Measure.pi P')) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hφ_int
    have h1_eq : ∫ x, Real.exp (Qn φ x) ∂(Measure.pi P) =
        ∫ x', ∫ x₀, Real.exp (Qn φ (Fin.insertNth 0 x₀ x')) ∂(P 0) ∂(Measure.pi P') := by
      rw [← hmp.symm.integral_comp' (fun x => Real.exp (Qn φ x))]
      exact integral_prod_symm _ hexp_prod_int
    let Φ : (Fin n → ℝ) → ℝ := fun z' => ∫ y₀, φ (Fin.insertNth 0 y₀ z') ∂(P 0)
    have hae0 : ∀ᵐ y₀ ∂(P 0), y₀ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← restrict_Icc01_eq_self (hP 0)]
      exact ae_restrict_mem measurableSet_Icc
    have hΦ_conv : ConvexOn ℝ (box n) Φ := by
      refine ⟨convex_box n, fun z₁ hz1 z₂ hz2 a b ha hb hab => ?_⟩
      have hcont_1 : ContinuousOn (fun y₀ => φ (Fin.insertNth 0 y₀ z₁)) (Set.Icc 0 1) :=
        hcont.comp (by fun_prop) fun y₀ hy0 => insertNth_zero_mem_box.mpr ⟨hy0, hz1⟩
      have hcont_2 : ContinuousOn (fun y₀ => φ (Fin.insertNth 0 y₀ z₂)) (Set.Icc 0 1) :=
        hcont.comp (by fun_prop) fun y₀ hy0 => insertNth_zero_mem_box.mpr ⟨hy0, hz2⟩
      have hz_c : a • z₁ + b • z₂ ∈ box n := (convex_box n) hz1 hz2 ha hb hab
      have hcont_c : ContinuousOn (fun y₀ => φ (Fin.insertNth 0 y₀ (a • z₁ + b • z₂))) (Set.Icc 0 1) :=
        hcont.comp (by fun_prop) fun y₀ hy0 => insertNth_zero_mem_box.mpr ⟨hy0, hz_c⟩
      have hint1 := integrable_of_continuousOn_Icc01 (hP 0) hcont_1
      have hint2 := integrable_of_continuousOn_Icc01 (hP 0) hcont_2
      have hintc := integrable_of_continuousOn_Icc01 (hP 0) hcont_c
      have hpt : ∀ y₀ ∈ Set.Icc (0 : ℝ) 1,
          φ (Fin.insertNth 0 y₀ (a • z₁ + b • z₂)) ≤
            a * φ (Fin.insertNth 0 y₀ z₁) + b * φ (Fin.insertNth 0 y₀ z₂) := fun y₀ hy0 => by
        have hy_eq : a * y₀ + b * y₀ = y₀ := by rw [← add_mul, hab, one_mul]
        have hlin := insertNth_zero_linear a b y₀ y₀ z₁ z₂
        rw [hy_eq] at hlin
        rw [hlin]
        simpa [smul_eq_mul] using hconv.2 (insertNth_zero_mem_box.mpr ⟨hy0, hz1⟩)
          (insertNth_zero_mem_box.mpr ⟨hy0, hz2⟩) ha hb hab
      have hsum_int : Integrable (fun y₀ => a * φ (Fin.insertNth 0 y₀ z₁) +
          b * φ (Fin.insertNth 0 y₀ z₂)) (P 0) :=
        (hint1.const_mul a).add (hint2.const_mul b)
      have hle := integral_mono_ae hintc hsum_int (hae0.mono hpt)
      rw [integral_add (hint1.const_mul a) (hint2.const_mul b),
        integral_const_mul, integral_const_mul] at hle
      exact hle
    have hΦ_cont : ContinuousOn Φ (box n) := by
      have hunif := (isCompact_box (n + 1)).uniformContinuousOn_of_continuous hcont
      rw [Metric.uniformContinuousOn_iff] at hunif
      rw [Metric.continuousOn_iff]
      intro z₁ hz1 ε hε
      obtain ⟨δ, hδ, hδ_unif⟩ := hunif (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun z₂ hz2 hz_dist => ?_⟩
      have hcont_1 : ContinuousOn (fun y₀ => φ (Fin.insertNth 0 y₀ z₁)) (Set.Icc 0 1) :=
        hcont.comp (by fun_prop) fun y₀ hy0 => insertNth_zero_mem_box.mpr ⟨hy0, hz1⟩
      have hcont_2 : ContinuousOn (fun y₀ => φ (Fin.insertNth 0 y₀ z₂)) (Set.Icc 0 1) :=
        hcont.comp (by fun_prop) fun y₀ hy0 => insertNth_zero_mem_box.mpr ⟨hy0, hz2⟩
      have hint1 := integrable_of_continuousOn_Icc01 (hP 0) hcont_1
      have hint2 := integrable_of_continuousOn_Icc01 (hP 0) hcont_2
      rw [Real.dist_eq]
      calc
        |Φ z₂ - Φ z₁| = |∫ y₀, (φ (Fin.insertNth 0 y₀ z₂) - φ (Fin.insertNth 0 y₀ z₁)) ∂(P 0)| := by
          dsimp [Φ]; rw [← integral_sub hint2 hint1]
        _ ≤ ∫ y₀, |φ (Fin.insertNth 0 y₀ z₂) - φ (Fin.insertNth 0 y₀ z₁)| ∂(P 0) :=
          abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, ε / 2 ∂(P 0) := by
          refine integral_mono_ae (hint2.sub hint1).abs (integrable_const _) (hae0.mono fun y₀ hy0 => ?_)
          have hdist_ins : dist (Fin.insertNth 0 y₀ z₂ : Fin (n + 1) → ℝ) (Fin.insertNth 0 y₀ z₁) < δ := by
            rw [dist_pi_lt_iff hδ]
            intro i
            refine Fin.cases (by simpa using hδ) (fun j => ?_) i
            simp only [Fin.insertNth_zero, Fin.cons_succ]
            rw [dist_eq_norm]
            exact lt_of_le_of_lt (norm_le_pi_norm (z₂ - z₁) j) (by rwa [← dist_eq_norm])
          have hlt_pt := hδ_unif (Fin.insertNth 0 y₀ z₂) (insertNth_zero_mem_box.mpr ⟨hy0, hz2⟩)
            (Fin.insertNth 0 y₀ z₁) (insertNth_zero_mem_box.mpr ⟨hy0, hz1⟩) hdist_ins
          rw [Real.dist_eq] at hlt_pt
          exact hlt_pt.le
        _ = ε / 2 := by simp
        _ < ε := half_lt_self hε
    have hx'_ineq : ∀ x' ∈ box n,
        ∫ x₀, Real.exp (Qn φ (Fin.insertNth 0 x₀ x')) ∂(P 0) ≤ Real.exp (Qn Φ x') := by
      intro x' hx'
      let φ₁ : ℝ → ℝ := fun x₀ => Qn (fun z' => φ (Fin.insertNth 0 x₀ z')) x'
      have hφ1_conv : ConvexOn ℝ (Set.Icc 0 1) φ₁ := by
        refine ⟨convex_Icc 0 1, fun x₁ hx1 x₂ hx2 a b ha hb hab => ?_⟩
        have hsc := Qn_slice_convex hconv hcont hx1 hx2 hx' hx' ha hb hab
        have hx_eq : a • x' + b • x' = x' := by rw [← add_smul, hab, one_smul]
        rwa [hx_eq] at hsc
      have hφ1_cont : ContinuousOn φ₁ (Set.Icc 0 1) := Qn_slice_continuousOn_fst hcont hx'
      have h1d := samson_1d_upper (hP 0) hφ1_conv hφ1_cont
      have heq_Q1 : ∀ x₀ : ℝ, Qn φ (Fin.insertNth 0 x₀ x') = Q1 φ₁ x₀ := fun x₀ =>
        Qn_succ_eq hcont hx'
      simp_rw [heq_Q1]
      have h_int_le : ∫ y₀, φ₁ y₀ ∂(P 0) ≤ Qn Φ x' := by
        have hpt_z' : ∀ z' ∈ box n,
            ∫ y₀, φ₁ y₀ ∂(P 0) ≤ Φ z' + (1 / 2 : ℝ) * ∑ j : Fin n, (x' j - z' j) ^ 2 := by
          intro z' hz'
          have hφ1_int := integrable_of_continuousOn_Icc01 (hP 0) hφ1_cont
          have hright_cont : ContinuousOn
              (fun y₀ => φ (Fin.insertNth 0 y₀ z') + (1 / 2 : ℝ) * ∑ j : Fin n, (x' j - z' j) ^ 2)
              (Set.Icc 0 1) :=
            (hcont.comp (by fun_prop) fun y₀ hy0 => insertNth_zero_mem_box.mpr ⟨hy0, hz'⟩).add
              continuousOn_const
          have hright_int := integrable_of_continuousOn_Icc01 (hP 0) hright_cont
          have hpt_y0 : ∀ y₀ ∈ Set.Icc (0 : ℝ) 1,
              φ₁ y₀ ≤ φ (Fin.insertNth 0 y₀ z') + (1 / 2 : ℝ) * ∑ j : Fin n, (x' j - z' j) ^ 2 := by
            intro y₀ hy0
            refine Qn_le (hcont.comp (by fun_prop) fun w hw =>
              insertNth_zero_mem_box.mpr ⟨hy0, hw⟩) x' hz'
          calc
            ∫ y₀, φ₁ y₀ ∂(P 0)
                ≤ ∫ y₀, (φ (Fin.insertNth 0 y₀ z') +
                    (1 / 2 : ℝ) * ∑ j : Fin n, (x' j - z' j) ^ 2) ∂(P 0) :=
                  integral_mono_ae hφ1_int hright_int (hae0.mono hpt_y0)
            _ = Φ z' + (1 / 2 : ℝ) * ∑ j : Fin n, (x' j - z' j) ^ 2 := by
                have hφ_y_int : Integrable (fun y₀ => φ (Fin.insertNth 0 y₀ z')) (P 0) :=
                  integrable_of_continuousOn_Icc01 (hP 0)
                    (hcont.comp (by fun_prop) fun y₀ hy0 => insertNth_zero_mem_box.mpr ⟨hy0, hz'⟩)
                rw [integral_add hφ_y_int (integrable_const _)]
                simp [Φ]
        refine le_csInf ((box_nonempty n).image _) ?_
        rintro _ ⟨z', hz', rfl⟩
        exact hpt_z' z' hz'
      exact h1d.trans (Real.exp_le_exp.mpr h_int_le)
    have h_outer1 : Integrable (fun x' => ∫ x₀, Real.exp (Qn φ (Fin.insertNth 0 x₀ x')) ∂(P 0))
        (Measure.pi P') := hexp_prod_int.integral_prod_right
    have h_outer2 : Integrable (fun x' => Real.exp (Qn Φ x')) (Measure.pi P') :=
      integrable_of_continuousOn_box hP' (Real.continuous_exp.comp_continuousOn (Qn_continuousOn hΦ_cont))
    have hΦ_eq : ∫ z', Φ z' ∂(Measure.pi P') = ∫ y, φ y ∂(Measure.pi P) := by
      rw [← hmp.symm.integral_comp' φ, integral_prod_symm _ hφ_prod_int]
      rfl
    calc
      ∫ x, Real.exp (Qn φ x) ∂(Measure.pi P)
          = ∫ x', ∫ x₀, Real.exp (Qn φ (Fin.insertNth 0 x₀ x')) ∂(P 0) ∂(Measure.pi P') := h1_eq
      _ ≤ ∫ x', Real.exp (Qn Φ x') ∂(Measure.pi P') :=
          integral_mono_ae h_outer1 h_outer2 ((ae_mem_box hP').mono hx'_ineq)
      _ ≤ Real.exp (∫ z', Φ z' ∂(Measure.pi P')) := samson_nd_upper n P' hP' Φ hΦ_conv hΦ_cont
      _ = Real.exp (∫ y, φ y ∂(Measure.pi P)) := by rw [hΦ_eq]

/-! ### 4. From Infimal Convolution to Concentration on Unit Cube and `[a, b]^n` -/

private lemma one_lip_Qn_lower {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn g (box n))
    (hLip : ∀ x ∈ box n, ∀ y ∈ box n, |g x - g y| ≤ Real.sqrt (∑ i, (x i - y i) ^ 2))
    {lam : ℝ} (hlam : 0 ≤ lam) {y : Fin n → ℝ} (hy : y ∈ box n) :
    lam * g y - lam ^ 2 / 2 ≤ Qn (fun z => lam * g z) y := by
  have hcomp : IsCompact
      ((fun z : Fin n → ℝ => lam * g z + (1 / 2 : ℝ) * ∑ i : Fin n, (y i - z i) ^ 2) '' box n) :=
    (isCompact_box n).image_of_continuousOn ((continuousOn_const.mul hcont).add (by fun_prop))
  refine le_csInf ((box_nonempty n).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  let d : ℝ := Real.sqrt (∑ i : Fin n, (y i - z i) ^ 2)
  have hd_sq : d ^ 2 = ∑ i : Fin n, (y i - z i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlip_yz : g y - g z ≤ d := (abs_le.mp (hLip y hy z hz)).2
  have h1 : lam * g y - lam * d ≤ lam * g z := by
    have := mul_le_mul_of_nonneg_left hlip_yz hlam
    linarith
  have h3 : lam * d - lam ^ 2 / 2 ≤ (1 / 2 : ℝ) * d ^ 2 := by linarith [sq_nonneg (d - lam)]
  dsimp only
  rw [← hd_sq]
  linarith

private lemma continuousOn_of_euclid_lip {n : ℕ} {S : Set (Fin n → ℝ)} {L : ℝ} (hL : 0 ≤ L)
    {f : (Fin n → ℝ) → ℝ}
    (hLip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    ContinuousOn f S := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  let M : ℝ := L * Real.sqrt n + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun y hy hdist => ?_⟩
  have hsum : ∑ i : Fin n, (x i - y i) ^ 2 ≤ (n : ℝ) * dist x y ^ 2 := by
    calc
      ∑ i : Fin n, (x i - y i) ^ 2 ≤ ∑ _i : Fin n, dist x y ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |x i - y i| ≤ dist x y := by rw [← Real.dist_eq]; exact norm_le_pi_norm (x - y) i
        nlinarith [abs_nonneg (x i - y i), dist_nonneg (x := x) (y := y), sq_abs (x i - y i)]
      _ = (n : ℝ) * dist x y ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsqrt : Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2) ≤ Real.sqrt n * dist x y := by
    calc
      Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2) ≤ Real.sqrt ((n : ℝ) * dist x y ^ 2) :=
        Real.sqrt_le_sqrt hsum
      _ = Real.sqrt n * Real.sqrt (dist x y ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
      _ = Real.sqrt n * dist x y := by rw [Real.sqrt_sq dist_nonneg]
  rw [Real.dist_eq]
  calc
    |f y - f x| = |f x - f y| := abs_sub_comm _ _
    _ ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2) := hLip x hx y hy
    _ ≤ L * (Real.sqrt n * dist x y) := mul_le_mul_of_nonneg_left hsqrt hL
    _ = (L * Real.sqrt n) * dist y x := by rw [dist_comm]; ring
    _ ≤ (L * Real.sqrt n) * (ε / M) :=
        mul_le_mul_of_nonneg_left hdist.le (by positivity)
    _ < M * (ε / M) :=
        mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (div_pos hε hM)
    _ = ε := mul_div_cancel₀ _ hM.ne'

private lemma samson_unit_box {n : ℕ} (P : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (hP : ∀ i, P i (Set.Icc 0 1) = 1)
    (g : (Fin n → ℝ) → ℝ) (hg_conv : ConvexOn ℝ (box n) g)
    (hg_cont : ContinuousOn g (box n))
    (hg_lip : ∀ x ∈ box n, ∀ y ∈ box n, |g x - g y| ≤ Real.sqrt (∑ i, (x i - y i) ^ 2))
    (hg_mean : ∫ x, g x ∂(Measure.pi P) = 0) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P) {x ∈ box n | t ≤ g x} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) ∧
      (Measure.pi P) {x ∈ box n | g x ≤ -t} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  have hg_int : Integrable g (Measure.pi P) := integrable_of_continuousOn_box hP hg_cont
  have ht_conv : ConvexOn ℝ (box n) (fun z => t * g z) := hg_conv.smul ht
  have ht_cont : ContinuousOn (fun z => t * g z) (box n) := continuousOn_const.mul hg_cont
  have ht_mean : ∫ y, t * g y ∂(Measure.pi P) = 0 := by
    rw [integral_const_mul, hg_mean, mul_zero]
  have hae := ae_mem_box hP
  have hQ_int : Integrable (Qn (fun z => t * g z)) (Measure.pi P) :=
    integrable_of_continuousOn_box hP (Qn_continuousOn ht_cont)
  have h_Q_lower : ∫ y, (t * g y - t ^ 2 / 2) ∂(Measure.pi P) ≤
      ∫ y, Qn (fun z => t * g z) y ∂(Measure.pi P) := by
    refine integral_mono_ae ((hg_int.const_mul t).sub (integrable_const _)) hQ_int
      (hae.mono fun y hy => ?_)
    have h1 := one_lip_Qn_lower hg_cont hg_lip ht hy
    exact h1
  have h_Q_int_lower : -(t ^ 2 / 2) ≤ ∫ y, Qn (fun z => t * g z) y ∂(Measure.pi P) := by
    have h_sub : ∫ y, (t * g y - t ^ 2 / 2) ∂(Measure.pi P) = -(t ^ 2 / 2) := by
      rw [integral_sub (hg_int.const_mul t) (integrable_const _), ht_mean]
      simp
    linarith
  have h_upper_exp : ∫ x, Real.exp (t * g x) ∂(Measure.pi P) ≤ Real.exp (t ^ 2 / 2) := by
    have hnd := samson_nd_upper n P hP (fun z => t * g z) ht_conv ht_cont
    rw [ht_mean, Real.exp_zero] at hnd
    have h_le1 : ∫ x, Real.exp (t * g x - t ^ 2 / 2) ∂(Measure.pi P) ≤
        ∫ x, Real.exp (Qn (fun z => t * g z) x) ∂(Measure.pi P) := by
      refine integral_mono_ae
        (integrable_of_continuousOn_box hP
          (Real.continuous_exp.comp_continuousOn
            (show ContinuousOn (fun z => t * g z - t ^ 2 / 2) (box n) from ht_cont.sub continuousOn_const)))
        (integrable_of_continuousOn_box hP (Real.continuous_exp.comp_continuousOn (Qn_continuousOn ht_cont)))
        (hae.mono fun y hy => Real.exp_le_exp.mpr (one_lip_Qn_lower hg_cont hg_lip ht hy))
    have h_le2 : ∫ x, Real.exp (t * g x - t ^ 2 / 2) ∂(Measure.pi P) ≤ 1 := h_le1.trans hnd
    have h_factor : (fun x => Real.exp (t * g x - t ^ 2 / 2)) =
        fun x => Real.exp (-(t ^ 2 / 2)) * Real.exp (t * g x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [h_factor, integral_const_mul] at h_le2
    have hpos : 0 < Real.exp (-(t ^ 2 / 2)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h_le2 (Real.exp_pos (t ^ 2 / 2)).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have h_lower_exp : ∫ x, Real.exp (-(t * g x)) ∂(Measure.pi P) ≤ Real.exp (t ^ 2 / 2) := by
    have hnd := samson_nd_lower n P hP (fun z => t * g z) ht_conv ht_cont
    have h_exp : Real.exp (-∫ y, Qn (fun z => t * g z) y ∂(Measure.pi P)) ≤ Real.exp (t ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact hnd.trans h_exp
  have hmarkov : ∀ {φ : (Fin n → ℝ) → ℝ} (hφ_int : Integrable (fun x => Real.exp (φ x)) (Measure.pi P))
      (hφ_bound : ∫ x, Real.exp (φ x) ∂(Measure.pi P) ≤ Real.exp (t ^ 2 / 2))
      (S : Set (Fin n → ℝ)) (hS : S ⊆ {x | Real.exp (t ^ 2) ≤ Real.exp (φ x)}),
      (Measure.pi P) S ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
    intro φ hφ_int hφ_bound S hS
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (Real.exp_pos (φ x)).le)
      hφ_int (Real.exp (t ^ 2))
    have hreal_S : (Measure.pi P).real S ≤ (Measure.pi P).real {x | Real.exp (t ^ 2) ≤ Real.exp (φ x)} :=
      measureReal_mono hS (measure_ne_top _ _)
    have heps_pos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
    have h_div : (Measure.pi P).real S ≤ Real.exp (-(t ^ 2) / 2) := by
      have h1 : Real.exp (t ^ 2) * (Measure.pi P).real S ≤ Real.exp (t ^ 2 / 2) :=
        (mul_le_mul_of_nonneg_left hreal_S heps_pos.le).trans (hm.trans hφ_bound)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(t ^ 2))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at h2
      simpa only [show -(t ^ 2) + t ^ 2 / 2 = -(t ^ 2) / 2 by ring] using h2
    calc
      (Measure.pi P) S = ENNReal.ofReal ((Measure.pi P).real S) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := ENNReal.ofReal_le_ofReal h_div
  refine ⟨?_, ?_⟩
  · refine hmarkov (integrable_of_continuousOn_box hP (Real.continuous_exp.comp_continuousOn ht_cont)) h_upper_exp _ ?_
    intro x hx
    rw [Set.mem_ofPred_eq, Real.exp_le_exp]
    nlinarith [hx.2]
  · refine hmarkov (integrable_of_continuousOn_box hP (Real.continuous_exp.comp_continuousOn ht_cont.neg)) h_lower_exp _ ?_
    intro x hx
    rw [Set.mem_ofPred_eq, Real.exp_le_exp]
    dsimp only [Pi.neg_apply]
    nlinarith [hx.2]

end SamsonHelpers

theorem solution {n : ℕ} (hn : 0 < n) (a b L t : ℝ)
    (hab : a < b) (hL : 0 < L) (ht : 0 ≤ t)
    (P : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i, P i (Set.Icc a b) = 1)
    (f : (Fin n → ℝ) → ℝ)
    (hconv : ConvexOn ℝ (Set.pi Set.univ (fun _ : Fin n => Set.Icc a b)) f)
    (hLip : ∀ x ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc a b),
      ∀ y ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc a b),
        |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    max ((Measure.pi P) {z | (∫ x, f x ∂(Measure.pi P)) + t ≤ f z})
        ((Measure.pi P) {z | f z ≤ (∫ x, f x ∂(Measure.pi P)) - t}) ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * L ^ 2 * (b - a) ^ 2))) := by
  let _ := hn
  have hba : 0 < b - a := sub_pos.mpr hab
  let toUnit : ℝ → ℝ := fun u => (u - a) / (b - a)
  let fromUnit : ℝ → ℝ := fun v => a + (b - a) * v
  have h_tf : ∀ u, fromUnit (toUnit u) = u := fun u => by
    dsimp [fromUnit, toUnit]; field_simp [hba.ne']; ring
  have h_ft : ∀ v, toUnit (fromUnit v) = v := fun v => by
    dsimp [fromUnit, toUnit]; field_simp [hba.ne']; ring
  have h_toUnit_mem : ∀ u, toUnit u ∈ Set.Icc (0 : ℝ) 1 ↔ u ∈ Set.Icc a b := fun u => by
    dsimp [toUnit]
    rw [Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  let e1 : ℝ ≃ᵐ ℝ :=
    { toFun := toUnit
      invFun := fromUnit
      left_inv := h_tf
      right_inv := h_ft
      measurable_toFun := by dsimp [toUnit]; fun_prop
      measurable_invFun := by dsimp [fromUnit]; fun_prop }
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrRight fun _ => e1
  let P01 : Fin n → Measure ℝ := fun i => (P i).map toUnit
  have hP01_prob : ∀ i, IsProbabilityMeasure (P01 i) := fun i =>
    Measure.isProbabilityMeasure_map e1.measurable.aemeasurable
  have hP01_icc : ∀ i, P01 i (Set.Icc 0 1) = 1 := fun i => by
    dsimp [P01]
    have hto_meas : Measurable toUnit := e1.measurable
    rw [Measure.map_apply hto_meas measurableSet_Icc]
    have hpre : toUnit ⁻¹' Set.Icc 0 1 = Set.Icc a b := by
      ext u; exact h_toUnit_mem u
    simpa [hpre] using hP i
  have hmap_pi : (Measure.pi P).map e = Measure.pi P01 :=
    Measure.pi_map_pi fun _ => e1.measurable.aemeasurable
  have hmp : MeasurePreserving e (Measure.pi P) (Measure.pi P01) := ⟨e.measurable, hmap_pi⟩
  let boxAB : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Icc a b)
  have h_F_mem : ∀ y ∈ box n, (fun i => fromUnit (y i)) ∈ boxAB := fun y hy i _ =>
    (h_toUnit_mem (fromUnit (y i))).mp (by simpa [h_ft] using hy i (Set.mem_univ i))
  have hf_cont_AB : ContinuousOn f boxAB := continuousOn_of_euclid_lip hL.le hLip
  let E_f : ℝ := ∫ x, f x ∂(Measure.pi P)
  have h_Ef_eq : E_f = ∫ y, f (fun i => fromUnit (y i)) ∂(Measure.pi P01) := by
    dsimp [E_f]
    rw [← hmp.symm.integral_comp' f]
    rfl
  let c : ℝ := L * (b - a)
  have hc : 0 < c := mul_pos hL hba
  let g : (Fin n → ℝ) → ℝ := fun y => (f (fun i => fromUnit (y i)) - E_f) / c
  have hg_conv : ConvexOn ℝ (box n) g := by
    refine ⟨convex_box n, fun y₁ hy1 y₂ hy2 α β hα hβ hαβ => ?_⟩
    have h_lin : (fun i => fromUnit (α * y₁ i + β * y₂ i)) =
        α • (fun i => fromUnit (y₁ i)) + β • (fun i => fromUnit (y₂ i)) := by
      ext i
      dsimp [fromUnit]
      calc
        a + (b - a) * (α * y₁ i + β * y₂ i)
            = (α + β) * a + (b - a) * (α * y₁ i + β * y₂ i) := by rw [hαβ, one_mul]
        _ = α * (a + (b - a) * y₁ i) + β * (a + (b - a) * y₂ i) := by ring
    dsimp [g]
    rw [h_lin]
    have hc_f := hconv.2 (h_F_mem y₁ hy1) (h_F_mem y₂ hy2) hα hβ hαβ
    simp only [smul_eq_mul] at hc_f ⊢
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc
      (f (α • (fun i => fromUnit (y₁ i)) + β • (fun i => fromUnit (y₂ i))) - E_f) * c⁻¹
          ≤ (α * f (fun i => fromUnit (y₁ i)) + β * f (fun i => fromUnit (y₂ i)) - E_f) * c⁻¹ :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right hc_f E_f) (inv_pos.mpr hc).le
      _ = α * ((f (fun i => fromUnit (y₁ i)) - E_f) * c⁻¹) +
            β * ((f (fun i => fromUnit (y₂ i)) - E_f) * c⁻¹) := by
          have hE : E_f = (α + β) * E_f := by rw [hαβ, one_mul]
          conv_lhs => rw [hE]
          ring
  have hg_cont : ContinuousOn g (box n) := by
    have hF_cont : Continuous (fun y : Fin n → ℝ => fun i => fromUnit (y i)) :=
      continuous_pi fun i => (continuous_const.add (continuous_const.mul (continuous_apply i)))
    exact ((hf_cont_AB.comp hF_cont.continuousOn h_F_mem).sub continuousOn_const).div_const c
  have hg_lip : ∀ x ∈ box n, ∀ y ∈ box n, |g x - g y| ≤ Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x hx y hy
    dsimp [g]
    have hdiff : (f (fun i => fromUnit (x i)) - E_f) / c - (f (fun i => fromUnit (y i)) - E_f) / c =
        (f (fun i => fromUnit (x i)) - f (fun i => fromUnit (y i))) / c := by ring
    rw [hdiff, abs_div, abs_of_pos hc, div_le_iff₀ hc]
    have hL_xy := hLip _ (h_F_mem x hx) _ (h_F_mem y hy)
    have hsum_eq : ∑ i : Fin n, (fromUnit (x i) - fromUnit (y i)) ^ 2 =
        (b - a) ^ 2 * ∑ i : Fin n, (x i - y i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [fromUnit]
      ring
    rw [hsum_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hba.le] at hL_xy
    calc
      |f (fun i => fromUnit (x i)) - f (fun i => fromUnit (y i))|
          ≤ L * ((b - a) * Real.sqrt (∑ i, (x i - y i) ^ 2)) := hL_xy
      _ = Real.sqrt (∑ i, (x i - y i) ^ 2) * c := by dsimp [c]; ring
  have hg_mean : ∫ y, g y ∂(Measure.pi P01) = 0 := by
    have h_f_int : Integrable (fun y => f (fun i => fromUnit (y i))) (Measure.pi P01) :=
      integrable_of_continuousOn_box hP01_icc
        (hf_cont_AB.comp (continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i))).continuousOn h_F_mem)
    dsimp [g]
    rw [integral_div, integral_sub h_f_int (integrable_const E_f), ← h_Ef_eq]
    simp
  let t' : ℝ := t / c
  have ht' : 0 ≤ t' := div_nonneg ht hc.le
  obtain ⟨hup_box, hlo_box⟩ := samson_unit_box P01 hP01_icc g hg_conv hg_cont hg_lip hg_mean ht'
  have hpi_boxAB : (Measure.pi P) boxAB = 1 := by
    dsimp [boxAB]
    rw [Measure.pi_pi]
    simp [hP]
  have hpi_compl : (Measure.pi P) boxABᶜ = 0 := by
    have hbox_meas : MeasurableSet boxAB :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc (a := a) (b := b)
    have h := measure_compl hbox_meas (measure_ne_top (Measure.pi P) _)
    rw [measure_univ] at h
    change (Measure.pi P) boxABᶜ = 1 - (Measure.pi P) boxAB at h
    rw [hpi_boxAB, tsub_self] at h
    exact h
  have hexp_eq : -(t' ^ 2) / 2 = -(t ^ 2) / (2 * L ^ 2 * (b - a) ^ 2) := by
    dsimp [t', c]
    field_simp [hL.ne', hba.ne']
  rw [hexp_eq] at hup_box hlo_box
  have h_le_inter : ∀ S : Set (Fin n → ℝ), (Measure.pi P) S ≤ (Measure.pi P) (S ∩ boxAB) := fun S => by
    calc
      (Measure.pi P) S ≤ (Measure.pi P) (S ∩ boxAB ∪ boxABᶜ) := by
        refine measure_mono fun z hz => ?_
        by_cases hzb : z ∈ boxAB
        · exact Or.inl ⟨hz, hzb⟩
        · exact Or.inr hzb
      _ ≤ (Measure.pi P) (S ∩ boxAB) + (Measure.pi P) boxABᶜ := measure_union_le _ _
      _ = (Measure.pi P) (S ∩ boxAB) := by rw [hpi_compl, add_zero]
  have h_upper : (Measure.pi P) {z | E_f + t ≤ f z} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * L ^ 2 * (b - a) ^ 2))) := by
    let S01 : Set (Fin n → ℝ) := {y ∈ box n | t' ≤ g y}
    have hS01_meas : MeasurableSet S01 :=
      (hg_cont.preimage_isClosed_of_isClosed (isClosed_box n) isClosed_Ici).measurableSet
    have h_pre : {z | E_f + t ≤ f z} ∩ boxAB = e ⁻¹' S01 := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, S01]
      constructor
      · rintro ⟨hz1, hz2⟩
        refine ⟨fun i _ => (h_toUnit_mem (z i)).mpr (hz2 i (Set.mem_univ i)), ?_⟩
        change t / c ≤ (f (fun i => fromUnit (toUnit (z i))) - E_f) / c
        simp_rw [h_tf]
        rw [div_le_div_iff_of_pos_right hc]
        linarith
      · rintro ⟨hy1, hy2⟩
        change t / c ≤ (f (fun i => fromUnit (toUnit (z i))) - E_f) / c at hy2
        simp_rw [h_tf] at hy2
        rw [div_le_div_iff_of_pos_right hc] at hy2
        refine ⟨by linarith, fun i _ => (h_toUnit_mem (z i)).mp (hy1 i (Set.mem_univ i))⟩
    calc
      (Measure.pi P) {z | E_f + t ≤ f z}
          ≤ (Measure.pi P) ({z | E_f + t ≤ f z} ∩ boxAB) := h_le_inter _
      _ = (Measure.pi P) (e ⁻¹' S01) := by rw [h_pre]
      _ = (Measure.pi P01) S01 := hmp.measure_preimage hS01_meas.nullMeasurableSet
      _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * L ^ 2 * (b - a) ^ 2))) := hup_box
  have h_lower : (Measure.pi P) {z | f z ≤ E_f - t} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * L ^ 2 * (b - a) ^ 2))) := by
    let S01 : Set (Fin n → ℝ) := {y ∈ box n | g y ≤ -t'}
    have hS01_meas : MeasurableSet S01 :=
      (hg_cont.preimage_isClosed_of_isClosed (isClosed_box n) isClosed_Iic).measurableSet
    have h_pre : {z | f z ≤ E_f - t} ∩ boxAB = e ⁻¹' S01 := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, S01]
      constructor
      · rintro ⟨hz1, hz2⟩
        refine ⟨fun i _ => (h_toUnit_mem (z i)).mpr (hz2 i (Set.mem_univ i)), ?_⟩
        change (f (fun i => fromUnit (toUnit (z i))) - E_f) / c ≤ -(t / c)
        simp_rw [h_tf, ← neg_div]
        rw [div_le_div_iff_of_pos_right hc]
        linarith
      · rintro ⟨hy1, hy2⟩
        change (f (fun i => fromUnit (toUnit (z i))) - E_f) / c ≤ -(t / c) at hy2
        simp_rw [h_tf, ← neg_div] at hy2
        rw [div_le_div_iff_of_pos_right hc] at hy2
        refine ⟨by linarith, fun i _ => (h_toUnit_mem (z i)).mp (hy1 i (Set.mem_univ i))⟩
    calc
      (Measure.pi P) {z | f z ≤ E_f - t}
          ≤ (Measure.pi P) ({z | f z ≤ E_f - t} ∩ boxAB) := h_le_inter _
      _ = (Measure.pi P) (e ⁻¹' S01) := by rw [h_pre]
      _ = (Measure.pi P01) S01 := hmp.measure_preimage hS01_meas.nullMeasurableSet
      _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * L ^ 2 * (b - a) ^ 2))) := hlo_box
  exact max_le h_upper h_lower

