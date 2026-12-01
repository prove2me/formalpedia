-- Prove2me | solution 1 for BOLDSelect.Balance.assumptions_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:22:13.52517+00:00
-- url     : https://prove2.me/submissions/5eaa180c-1678-4340-9334-c03938e6a929

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma expφ_le (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) : u / θ - 1 - Real.log (u / θ) ≤ (u - θ) ^ 2 / (u * θ) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hu)
  rw [Real.log_div hθ.ne' hu.ne'] at h
  rw [Real.log_div hu.ne' hθ.ne']
  have e : (u - θ) ^ 2 / (u * θ) = u / θ - 1 + (θ / u - 1) := by field_simp; ring
  rw [e]; linarith

lemma expφ_ge_sq (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    (Real.sqrt (u / θ) - 1) ^ 2 ≤ u / θ - 1 - Real.log (u / θ) := by
  have ht : 0 < u / θ := div_pos hu hθ
  set t := u / θ
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hlog : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht.le]; ring
  have := Real.log_le_sub_one_of_pos hs0
  rw [hlog]; nlinarith

lemma expφ_lower (u θ ε B : ℝ) (hu : 0 < u) (hθ : 0 < θ) (hθB : θ ≤ B) (hε0 : 0 < ε)
    (hε : ε < |u - θ|) : min (ε ^ 2 / (9 * B ^ 2)) 1 ≤ u / θ - 1 - Real.log (u / θ) := by
  have hB : 0 < B := lt_of_lt_of_le hθ hθB
  refine le_trans ?_ (expφ_ge_sq u θ hu hθ)
  have ht : 0 < u / θ := div_pos hu hθ
  set s := Real.sqrt (u / θ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = u / θ := Real.sq_sqrt ht.le
  by_cases h2 : s ≤ 2
  · refine le_trans (min_le_left _ _) ?_
    -- `(s-1)^2 (s+1)^2 = ((u-θ)/θ)^2 ≥ ε^2/B^2`
    have hdiff : (s - 1) ^ 2 * (s + 1) ^ 2 = ((u - θ) / θ) ^ 2 := by
      have : (s - 1) * (s + 1) = (u - θ) / θ := by
        rw [show (s - 1) * (s + 1) = s ^ 2 - 1 by ring, hsq]; field_simp
      rw [← this]; ring
    have hq : ε ^ 2 / B ^ 2 ≤ ((u - θ) / θ) ^ 2 := by
      rw [div_pow, ← sq_abs (u - θ)]
      apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hε0.le hε.le 2) (by positivity)
        (pow_le_pow_left₀ hθ.le hθB 2)
    have h9 : (s + 1) ^ 2 ≤ 9 := by nlinarith
    have hpos : 0 < (s + 1) ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have : ε ^ 2 / B ^ 2 * B ^ 2 = ε ^ 2 := by field_simp
    have h3 : ε ^ 2 ≤ ((u - θ) / θ) ^ 2 * B ^ 2 := by
      have := mul_le_mul_of_nonneg_right hq (sq_nonneg B); linarith
    nlinarith [sq_nonneg (s - 1)]
  · refine le_trans (min_le_right _ _) ?_
    nlinarith

lemma expD_lower (u θ ε B : ℝ) (hu : 0 < u) (hθ : 0 < θ) (hθB : θ ≤ B) (hε0 : 0 < ε)
    (hε : ε < |u - θ|) : min (ε / (2 * B ^ 2)) (1 / (2 * B)) ≤ |1 / θ - 1 / u| := by
  have hB : 0 < B := lt_of_lt_of_le hθ hθB
  have e : |1 / θ - 1 / u| = |u - θ| / (u * θ) := by
    rw [show 1 / θ - 1 / u = (u - θ) / (u * θ) by field_simp, abs_div,
      abs_of_pos (by positivity : 0 < u * θ)]
  rw [e]
  by_cases h : u ≤ 2 * B
  · refine le_trans (min_le_left _ _) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : u * θ ≤ 2 * B * B := mul_le_mul h hθB hθ.le (by positivity)
    nlinarith
  · refine le_trans (min_le_right _ _) ?_
    push Not at h
    have h1 : u / 2 ≤ |u - θ| := by
      rw [abs_of_pos (by linarith)]; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith


lemma gam_pdf_meas (k r : ℝ) : Measurable (gammaPDF k r) :=
  (measurable_gammaPDFReal k r).ennreal_ofReal

lemma gam_pdf_mul (k r x : ℝ) (hk : 0 < k) (hr : 0 < r) :
    (gammaPDF k r x).toReal • x =
      indicator (Ioi 0) (fun x => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) x := by
  rw [smul_eq_mul]
  by_cases h : 0 < x
  · rw [gammaPDF_of_nonneg h.le, indicator_of_mem (show x ∈ Ioi (0:ℝ) from h),
      ENNReal.toReal_ofReal (by positivity), Real.rpow_sub_one h.ne']
    field_simp
  · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from h)]
    by_cases h0 : x = 0
    · subst h0; simp
    · rw [gammaPDF_of_neg (lt_of_le_of_ne (not_lt.1 h) h0)]; simp

lemma gam_integrableOn (k r : ℝ) (hk : 0 < k) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := r) (by linarith)
    (by norm_num) hr
  have h2 := h.const_mul (r ^ k / Real.Gamma k)
  exact IntegrableOn.congr_fun h2 (fun x _ => by simp [Real.rpow_one]) measurableSet_Ioi

lemma gam_integrable (k r : ℝ) (hk : 0 < k) (hr : 0 < r) : Integrable id (gammaMeasure k r) := by
  unfold gammaMeasure
  rw [integrable_withDensity_iff_integrable_smul' (gam_pdf_meas k r)
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have : (fun x => (gammaPDF k r x).toReal • id x) =
      indicator (Ioi 0) (fun x => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) := by
    funext x; exact gam_pdf_mul k r x hk hr
  rw [this, integrable_indicator_iff measurableSet_Ioi]
  exact gam_integrableOn k r hk hr

lemma gam_mean (k r : ℝ) (hk : 0 < k) (hr : 0 < r) : ∫ x, x ∂(gammaMeasure k r) = k / r := by
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (gam_pdf_meas k r)
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have : (fun x => (gammaPDF k r x).toReal • x) =
      indicator (Ioi 0) (fun x => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) := by
    funext x; exact gam_pdf_mul k r x hk hr
  rw [this, integral_indicator measurableSet_Ioi, integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (r := r) (by linarith) hr
  have e : ∫ x in Ioi (0:ℝ), x ^ k * Real.exp (-(r * x)) =
      ∫ t in Ioi (0:ℝ), t ^ (k + 1 - 1) * Real.exp (-(r * t)) := by
    congr 1; funext t; norm_num
  rw [e, h, Real.Gamma_add_one hk.ne', Real.div_rpow zero_le_one hr.le, Real.one_rpow,
    Real.rpow_add_one hr.ne']
  have hΓ := (Real.Gamma_pos_of_pos hk).ne'
  have hrk := (Real.rpow_pos_of_pos hr k).ne'
  field_simp

lemma gam_Iic_zero (k r : ℝ) : gammaMeasure k r (Iic 0) = 0 := by
  unfold gammaMeasure
  rw [withDensity_apply _ measurableSet_Iic, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
  exact lintegral_gammaPDF_of_nonpos (le_refl 0)

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
  (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
include hk hFam
set_option linter.unusedSectionVars false

lemma gmf_rateI_pos (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateI Fam x u θ = ((k x * (u / θ - 1 - Real.log (u / θ)) : ℝ) : EReal) := by
  rw [rateI_gamma Fam k hk hFam x u θ hθ, if_pos hu]

lemma gmf_rateI_top_u (x : Fin M) (u θ : ℝ) (hu : u ≤ 0) (hθ : 0 < θ) :
    rateI Fam x u θ = ⊤ := by
  rw [rateI_gamma Fam k hk hFam x u θ hθ, if_neg (not_lt.2 hu)]

lemma gmf_rateI_top_θ (x : Fin M) (u θ : ℝ) (hθ : θ ≤ 0) (hne : u ≠ θ) :
    rateI Fam x u θ = ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (not_lt.2 hθ)]
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / (u - θ)))
  rw [lintegral_dirac' _ (by fun_prop), id, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hd : u - θ ≠ 0 := sub_ne_zero.2 hne
  have : (|y| + 1) / (u - θ) * u - (|y| + 1) / (u - θ) * θ = |y| + 1 := by
    field_simp
  rw [this]; linarith [le_abs_self y]

lemma gmf_effDom (x : Fin M) : effDom Fam x = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  apply Subset.antisymm
  · intro p hp
    have hS : {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
    have hp' : rateI Fam x p.1 p.2 ≠ ⊤ := mem_of_mem_nhds hS
    by_cases hθ : 0 < p.2
    · refine ⟨?_, hθ⟩
      by_contra hu
      exact hp' (gmf_rateI_top_u Fam k hk hFam x p.1 p.2 (not_lt.1 hu) hθ)
    · exfalso
      by_cases hne : p.1 = p.2
      · have hcont : Continuous (fun t : ℝ => (p.1, p.2 - t)) := by fun_prop
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (p.1, p.2 - t) ∈ {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} := by
          apply hcont.continuousAt.preimage_mem_nhds
          simpa using hS
        obtain ⟨t, ht, ht0⟩ := (hev.filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
        have ht0' : 0 < t := ht0
        exact ht (gmf_rateI_top_θ Fam k hk hFam x p.1 (p.2 - t) (by linarith [not_lt.1 hθ])
          (by rw [hne]; linarith))
      · exact hp' (gmf_rateI_top_θ Fam k hk hFam x p.1 p.2 (not_lt.1 hθ) hne)
  · intro p hp
    have hO : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    refine interior_mono ?_ (hO.interior_eq.symm ▸ hp)
    intro q hq
    rw [Set.mem_ofPred_eq, gmf_rateI_pos Fam k hk hFam x q.1 q.2 hq.1 hq.2]
    exact EReal.coe_ne_top _

lemma gmf_rateD (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateD Fam x u θ = k x * (1 / θ - 1 / u) := by
  have hloc : (fun v => (rateI Fam x v θ).toReal) =ᶠ[𝓝 u]
      fun v => k x * (v / θ - 1 - Real.log (v / θ)) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [gmf_rateI_pos Fam k hk hFam x v θ hv hθ, EReal.toReal_coe]
  unfold rateD
  rw [hloc.deriv_eq]
  have hd : HasDerivAt (fun v => k x * (v / θ - 1 - Real.log (v / θ)))
      (k x * (1 / θ - (1 / θ) / (u / θ))) u := by
    have h1 : HasDerivAt (fun v => v / θ) (1 / θ) u := by
      simpa using (hasDerivAt_id u).div_const θ
    exact ((h1.sub_const 1).sub (h1.log (by positivity))).const_mul (k x)
  rw [hd.deriv]
  field_simp

lemma gmf_rateD_hasDeriv (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    HasDerivAt (fun v => rateD Fam x v θ) (k x / u ^ 2) u := by
  have hloc : (fun v => rateD Fam x v θ) =ᶠ[𝓝 u] fun v => k x * (1 / θ - 1 / v) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact gmf_rateD Fam k hk hFam x v θ hv hθ
  refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
  have := ((hasDerivAt_inv hu.ne').const_sub (1 / θ)).const_mul (k x)
  have e1 : (fun v => k x * (1 / θ - 1 / v)) = fun y => k x * (1 / θ - y⁻¹) := by
    funext v; simp [one_div]
  have e2 : k x / u ^ 2 = k x * - -(u ^ 2)⁻¹ := by rw [neg_neg, div_eq_mul_inv]
  rw [e1, e2]
  exact this

end family

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ a b : Fin M → ℝ) (ha : ∀ x, 0 < a x) (hH : ∀ x, a x < b x ∧ μ x ∈ Ioo (a x) (b x)) :
    (∀ x θ, IsProbabilityMeasure (Fam x θ)) ∧
    ParameterSpace Fam μ (fun _ => Ioi 0) a b ∧
    Assumption1 Fam a b ∧ Assumption2 Fam a b ∧ Assumption3 Fam ∧
    (∀ x, ∃ D2 : ℝ → ℝ → ℝ,
      (∀ θ u, (u, θ) ∈ effDom Fam x →
        HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u ∧ 0 < D2 u θ) ∧
      ∀ q ∈ Ioi (0 : ℝ), ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q)) := by
  have hED : ∀ x, effDom Fam x = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := gmf_effDom Fam k hk hFam
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- probability measures
    intro x θ
    rw [hFam]
    split_ifs with h
    · exact isProbabilityMeasure_gammaMeasure (hk x) (div_pos (hk x) h)
    · infer_instance
  · -- the parameter-space convention
    refine ⟨fun x => ⟨isOpen_Ioi, ordConnected_Ioi, fun t ht => lt_of_lt_of_le (ha x) ht.1, ?_⟩,
      fun x θ hθ => ?_, fun x y θ hθ θ' hθ' u hu => ?_⟩
    · have hμ : 0 < μ x := (ha x).trans (hH x).2.1
      rw [hFam, if_pos hμ, compl_Ioi]
      exact gam_Iic_zero _ _
    · have hθ' : 0 < θ := hθ
      rw [hFam, if_pos hθ']
      refine ⟨gam_integrable _ _ (hk x) (div_pos (hk x) hθ'), ?_⟩
      rw [gam_mean _ _ (hk x) (div_pos (hk x) hθ')]
      have := (hk x).ne'
      field_simp
    · rw [hED x]
      have h1 : 0 < θ := hθ
      have h2 : 0 < θ' := hθ'
      refine ⟨?_, h1⟩
      rcases le_total θ θ' with h | h
      · rw [uIcc_of_le h] at hu; exact lt_of_lt_of_le h1 hu.1
      · rw [uIcc_of_ge h] at hu; exact lt_of_lt_of_le h2 hu.1
  · -- Assumption 1
    intro x ε hε
    set B := b x
    have hB : 0 < B := (ha x).trans (hH x).1
    have hkx := hk x
    set m1 := min (ε ^ 2 / (9 * B ^ 2)) 1
    set m2 := min (ε / (2 * B ^ 2)) (1 / (2 * B))
    have hm1 : 0 < m1 := lt_min (by positivity) one_pos
    have hm2 : 0 < m2 := lt_min (by positivity) (by positivity)
    refine ⟨k x * min m1 m2, by positivity, ?_⟩
    intro θ hθ u hu
    have hθ0 : 0 < θ := lt_of_lt_of_le (ha x) hθ.1
    constructor
    · by_cases hu0 : 0 < u
      · rw [gmf_rateI_pos Fam k hk hFam x u θ hu0 hθ0, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans (expφ_lower u θ ε B hu0 hθ0 hθ.2 hε hu)) hkx.le
      · rw [gmf_rateI_top_u Fam k hk hFam x u θ (not_lt.1 hu0) hθ0]; exact le_top
    · intro hd
      rw [hED x] at hd
      rw [gmf_rateD Fam k hk hFam x u θ hd.1 hθ0, abs_mul, abs_of_pos hkx]
      exact mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (expD_lower u θ ε B hd.1 hθ0 hθ.2 hε hu)) hkx.le
  · -- Assumption 2
    intro x
    have hkx := hk x
    refine ⟨fun θ _ u hd => ?_, fun ε hε => ?_⟩
    · rw [hED x] at hd
      obtain ⟨hu, hθ⟩ := hd
      have hO : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ∈ 𝓝 (u, θ) :=
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hu, hθ⟩
      constructor
      · have hev : (fun p : ℝ × ℝ =>
            ((k x * (p.1 / p.2 - 1 - Real.log (p.1 / p.2)) : ℝ) : EReal)) =ᶠ[𝓝 (u, θ)]
            (fun p : ℝ × ℝ => rateI Fam x p.1 p.2) := by
          filter_upwards [hO] with p hp
          rw [gmf_rateI_pos Fam k hk hFam x p.1 p.2 hp.1 hp.2]
        refine ContinuousAt.congr ?_ hev
        apply continuous_coe_real_ereal.continuousAt.comp
        have c1 : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (u, θ) :=
          continuousAt_fst.div continuousAt_snd hθ.ne'
        exact continuousAt_const.mul ((c1.sub continuousAt_const).sub (c1.log (div_pos hu hθ).ne'))
      · have hev : (fun p : ℝ × ℝ => k x * (1 / p.2 - 1 / p.1)) =ᶠ[𝓝 (u, θ)]
            (fun p : ℝ × ℝ => rateD Fam x p.1 p.2) := by
          filter_upwards [hO] with p hp
          rw [gmf_rateD Fam k hk hFam x p.1 p.2 hp.1 hp.2]
        refine ContinuousAt.congr ?_ hev
        exact continuousAt_const.mul ((continuousAt_const.div continuousAt_snd hθ.ne').sub
          (continuousAt_const.div continuousAt_fst hu.ne'))
    · set A := a x
      have hA : 0 < A := ha x
      set ε' := ε / k x with hε'
      have hε'0 : 0 < ε' := div_pos hε hkx
      have hkε : k x * ε' = ε := by rw [hε']; field_simp
      refine ⟨min (A / 2) (min (A * ε' / 4) (A ^ 2 * ε' / 4)), by positivity, ?_⟩
      intro θ hθ u hu
      have hθA : A ≤ θ := hθ.1
      have hθ0 : 0 < θ := lt_of_lt_of_le hA hθA
      have hδ1 : |u - θ| < A / 2 := lt_of_lt_of_le hu (min_le_left _ _)
      have hδ2 : |u - θ| < A * ε' / 4 :=
        lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_left _ _))
      have hδ3 : |u - θ| < A ^ 2 * ε' / 4 :=
        lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_right _ _))
      have hu' := abs_lt.1 hδ1
      have huA : A / 2 < u := by linarith
      have hu0 : 0 < u := by linarith
      have huθ : A ^ 2 / 2 ≤ u * θ := by nlinarith
      constructor
      · rw [gmf_rateI_pos Fam k hk hFam x u θ hu0 hθ0, EReal.coe_lt_coe_iff, ← hkε]
        apply mul_lt_mul_of_pos_left _ hkx
        refine lt_of_le_of_lt (expφ_le u θ hu0 hθ0) ?_
        rw [div_lt_iff₀ (by positivity)]
        have h1 : (u - θ) ^ 2 ≤ |u - θ| * (A / 2) := by
          rw [← sq_abs]; nlinarith [abs_nonneg (u - θ)]
        have h2 : |u - θ| * (A / 2) < A * ε' / 4 * (A / 2) :=
          mul_lt_mul_of_pos_right hδ2 (by positivity)
        nlinarith
      · rw [gmf_rateD Fam k hk hFam x u θ hu0 hθ0, abs_mul, abs_of_pos hkx, ← hkε]
        apply mul_lt_mul_of_pos_left _ hkx
        have e : |1 / θ - 1 / u| = |u - θ| / (u * θ) := by
          rw [show 1 / θ - 1 / u = (u - θ) / (u * θ) by field_simp, abs_div,
            abs_of_pos (by positivity : 0 < u * θ)]
        rw [e, div_lt_iff₀ (by positivity)]
        nlinarith
  · -- Assumption 3
    intro x y
    have hkx := hk x
    have hky := hk y
    refine ⟨k x / k y, div_pos hkx hky, fun u θ _ hx hy => ?_⟩
    rw [hED x] at hx
    rw [gmf_rateD Fam k hk hFam x u θ hx.1 hx.2, gmf_rateD Fam k hk hFam y θ u hx.2 hx.1,
      abs_mul, abs_mul, abs_of_pos hkx, abs_of_pos hky, abs_sub_comm (1 / θ) (1 / u)]
    apply le_of_eq
    field_simp
  · -- curvature
    intro x
    have hkx := hk x
    refine ⟨fun u _ => k x / u ^ 2, fun θ u hd => ?_, fun q hq => ?_⟩
    · rw [hED x] at hd
      exact ⟨gmf_rateD_hasDeriv Fam k hk hFam x u θ hd.1 hd.2, by have := hd.1; positivity⟩
    · have hq' : (0:ℝ) < q := hq
      exact continuousAt_const.div (continuousAt_fst.pow 2) (by simp; exact hq'.ne')
