-- Prove2me | solution 1 for BOLDSelect.Balance.assumption4_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:27:29.025626+00:00
-- url     : https://prove2.me/submissions/0031f120-a5bb-4e28-8dfc-a07f626f4a27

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


namespace BOLDSelect.Balance

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
  (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
include hk hFam

lemma gmf_dI_dθ (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    deriv (fun t => (rateI Fam x u t).toReal) θ = k x * (-(u / θ ^ 2) + 1 / θ) := by
  have hloc : (fun t => (rateI Fam x u t).toReal) =ᶠ[𝓝 θ]
      fun t => k x * (u * t⁻¹ - 1 - (Real.log u - Real.log t)) := by
    filter_upwards [Ioi_mem_nhds hθ] with t ht
    rw [gmf_rateI_pos Fam k hk hFam x u t hu ht, EReal.toReal_coe,
      Real.log_div hu.ne' (ne_of_gt ht), div_eq_mul_inv]
  rw [hloc.deriv_eq]
  have h1 : HasDerivAt (fun t => u * t⁻¹) (u * (-(θ ^ 2)⁻¹)) θ :=
    (hasDerivAt_inv hθ.ne').const_mul u
  have h2 : HasDerivAt (fun t => Real.log u - Real.log t) (-(θ⁻¹)) θ := by
    simpa using (Real.hasDerivAt_log hθ.ne').const_sub (Real.log u)
  have hd : HasDerivAt (fun t => k x * (u * t⁻¹ - 1 - (Real.log u - Real.log t)))
      (k x * (u * (-(θ ^ 2)⁻¹) - -(θ⁻¹))) θ := ((h1.sub_const 1).sub h2).const_mul (k x)
  rw [hd.deriv]
  field_simp
  ring

lemma gmf_dD_dθ (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    deriv (fun t => rateD Fam x u t) θ = -(k x / θ ^ 2) := by
  have hloc : (fun t => rateD Fam x u t) =ᶠ[𝓝 θ] fun t => k x * (t⁻¹ - 1 / u) := by
    filter_upwards [Ioi_mem_nhds hθ] with t ht
    rw [gmf_rateD Fam k hk hFam x u t hu ht, one_div]
  rw [hloc.deriv_eq, (((hasDerivAt_inv hθ.ne').sub_const (1 / u)).const_mul (k x)).deriv]
  ring

end family

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ) :
    Assumption4 Fam := by
  intro x
  have hED := gmf_effDom Fam k hk hFam x
  have hne : ∀ p ∈ effDom Fam x, p.2 ≠ 0 := fun p hp => by
    rw [hED] at hp; exact hp.2.ne'
  constructor
  · have hg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => k x * (-(p.1 / p.2 ^ 2) + 1 / p.2))
        (effDom Fam x) := by
      apply contDiffOn_const.mul
      apply ContDiffOn.add
      · exact (contDiffOn_fst.div (contDiffOn_snd.pow 2) (fun p hp => pow_ne_zero 2 (hne p hp))).neg
      · exact contDiffOn_const.div contDiffOn_snd hne
    refine hg.congr (fun p hp => ?_)
    have hp' := hp; rw [hED] at hp'
    exact gmf_dI_dθ Fam k hk hFam x p.1 p.2 hp'.1 hp'.2
  · have hg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => -(k x / p.2 ^ 2)) (effDom Fam x) :=
      (contDiffOn_const.div (contDiffOn_snd.pow 2) (fun p hp => pow_ne_zero 2 (hne p hp))).neg
    refine hg.congr (fun p hp => ?_)
    have hp' := hp; rw [hED] at hp'
    exact gmf_dD_dθ Fam k hk hFam x p.1 p.2 hp'.1 hp'.2
