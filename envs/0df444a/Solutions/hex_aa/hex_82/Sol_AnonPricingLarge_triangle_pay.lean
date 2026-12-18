-- Prove2me | solution 1 for AnonPricingLarge.triangle_pay
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:55:35.840397+00:00
-- url     : https://prove2.me/submissions/1e721c98-c77b-4273-807a-1499e3d6f38f

import Definitions.hex_01.hex_75.Def_AnonPricingLarge_triLaw
open AnonPricingLarge
open MeasureTheory Set Filter Topology
noncomputable section

private lemma envelope_lip {X P : ℝ → ℝ} (hX : ∀ t, 0 ≤ t → 0 ≤ X t ∧ X t ≤ 1)
    (hIC : ∀ t r, 0 ≤ t → 0 ≤ r → t*X r - P r ≤ t*X t - P t)
    {c : ℝ} (hc : 0 ≤ c) :
    LipschitzOnWith 1 (fun t => t*X t - P t) (uIcc 0 c) := by
  apply LipschitzOnWith.of_dist_le_mul
  rw [uIcc_of_le hc]
  intro t ht r hr
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  wlog h : r ≤ t generalizing r t
  · simpa [abs_sub_comm] using this r hr t ht (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]
  obtain ⟨hlo,hhi⟩ := hX t ht.1
  have hh := hIC r t hr.1 ht.1
  have hh' := hIC t r ht.1 hr.1
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (hX r hr.1).1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hhi)]

private lemma envelope (X P : ℝ → ℝ) (hX : ∀ t, 0 ≤ t → 0 ≤ X t ∧ X t ≤ 1)
    (hIC : ∀ t r, 0 ≤ t → 0 ≤ r → t*X r-P r ≤ t*X t-P t)
    (hIR : P 0 ≤ 0) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    (∫ t in 0..c, P t*(a/(a+t)^2)) ≤ a/(a+c)*(c*X c-P c) + P 0 := by
  let U := fun t : ℝ => t*X t-P t
  let W := fun t : ℝ => a/(a+t)
  have hU : AbsolutelyContinuousOnInterval U 0 c := (envelope_lip hX hIC hc.le).absolutelyContinuousOnInterval
  have hp (t : ℝ) (ht : t ∈ uIcc 0 c) : 0 < a+t := by rw [uIcc_of_le hc.le] at ht; linarith [ht.1]
  have hW : AbsolutelyContinuousOnInterval W 0 c := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact contDiffOn_const.div (contDiffOn_const.add contDiffOn_id) fun t ht => (hp t ht).ne'
  have hUW := hU.fun_mul hW
  have hxmono : MonotoneOn X (Ici 0) := by
    intro t ht r hr htr
    obtain he | h := htr.eq_or_lt
    · simp [he]
    have hh := hIC r t hr ht
    have hh' := hIC t r ht hr
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hn)]
  have hpmono : MonotoneOn P (uIcc 0 c) := by
    rw [uIcc_of_le hc.le]
    intro t ht r hr htr
    have hh := hIC t r ht.1 hr.1
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (hxmono ht.1 hr.1 htr))]
  have hi : IntervalIntegrable (fun t => P t*(a/(a+t)^2)) volume 0 c :=
    hpmono.intervalIntegrable.mul_continuousOn (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun t ht => pow_ne_zero _ (hp t ht).ne')
  have hmin (t : ℝ) (ht : 0 < t) : IsLocalMin (fun z => U z-(z*X t-P t)) t := by
    filter_upwards [Ioi_mem_nhds ht] with z hz
    dsimp [U]
    linarith [hIC z t hz.le ht.le]
  have hu' (t : ℝ) (ht : 0 < t) (h : DifferentiableAt ℝ U t) : deriv U t = X t := by
    have hd := h.hasDerivAt.sub ((((hasDerivAt_id t).mul_const (X t)).sub_const (P t)))
    apply sub_eq_zero.mp
    simpa using hd.deriv.symm.trans (hmin t ht).deriv_eq_zero
  have hw' (t : ℝ) (ht : t ∈ uIcc 0 c) : HasDerivAt W (-a/(a+t)^2) t := by
    convert (hasDerivAt_const t a).div ((hasDerivAt_id t).const_add a) (hp t ht).ne' using 1 <;> first | rfl | simp
  have he : (∫ t in 0..c, P t*(a/(a+t)^2)) ≤ ∫ t in 0..c, deriv (fun z => U z*W z) t := by
    apply intervalIntegral.integral_mono_ae_restrict hc.le hi hUW.intervalIntegrable_deriv
    have hh := hU.ae_differentiableAt.filter_mono (ae_restrict_le (μ:=volume) (s:=Icc (0:ℝ) c))
    have hz : ∀ᵐ (t:ℝ) ∂volume.restrict (Icc 0 c), t ≠ 0 :=
      (show ∀ᵐ (t:ℝ) ∂volume, t ≠ 0 by rw [ae_iff]; simp).filter_mono ae_restrict_le
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc,hh,hz] with t ht hd hne
    have ht' : t ∈ uIcc 0 c := (uIcc_of_le hc.le).symm ▸ ht
    have hd' := hd ht'
    change _ ≤ deriv (U * W) t
    rw [(hd'.hasDerivAt.mul (hw' t ht')).deriv,hu' t (lt_of_le_of_ne ht.1 hne.symm) hd']
    unfold W U
    have hpos := hp t ht'
    field_simp
    nlinarith [mul_nonneg (sq_nonneg a) (hX t ht.1).1]
  rw [hUW.integral_deriv_eq_sub] at he
  simp [U,W,ha.ne'] at he
  linarith

private lemma density_integral {μ : Measure ℝ} (a : ℝ) (ha : 0 < a) (P : ℝ → ℝ) :
    (∫ t, P t ∂μ.withDensity (fun z => ENNReal.ofReal (a/(a+z)^2))) =
      ∫ t, P t*(a/(a+t)^2) ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact .of_forall fun t => by dsimp only; rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_comm]

theorem solution (r q : ℝ) (hr : 0 < r) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (X P : ℝ → ℝ) (hX : ∀ t, 0 ≤ t → 0 ≤ X t ∧ X t ≤ 1)
    (hIC : ∀ t v, 0 ≤ t → 0 ≤ v → t*X v-P v ≤ t*X t-P t)
    (hIR : P 0 ≤ 0) (hi : Integrable P (triLaw r q)) :
    (∫ t, P t ∂triLaw r q) ≤ if q = 0 then r else r * X (r/q) := by
  by_cases hzero : q = 0
  · subst q
    simp only [triLaw,if_true] at hi ⊢
    rw [density_integral r hr P, ← restrict_Ioi_eq_restrict_Ici]
    have hg := (integrable_withDensity_iff_integrable_smul' (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
    have hgi : IntegrableOn (fun t => P t*(r/(r+t)^2)) (Ioi 0) := by
      rw [IntegrableOn,restrict_Ioi_eq_restrict_Ici]
      apply hg.congr
      exact .of_forall fun t => by dsimp only; rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_comm]
    apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hgi (tendsto_id (α:=ℝ) (x:=atTop)))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
    have hh := envelope X P hX hIC hIR r c hr hc
    apply hh.trans
    have hp := hIC 0 c le_rfl hc.le
    simp only [zero_mul,zero_sub,neg_le_neg_iff] at hp
    have hx := (hX c hc.le).2
    rw [div_mul_eq_mul_div,div_add',div_le_iff₀ (by positivity)] <;>
      nlinarith [mul_nonneg (mul_nonneg hr.le hc.le) (sub_nonneg.mpr hx),mul_nonneg hr.le (sub_nonneg.mpr hp),
        mul_nonpos_of_nonneg_of_nonpos hc.le hIR]
  · rw [if_neg hzero]
    by_cases hone : q = 1
    · subst q
      simp [triLaw] at hi ⊢
      have h := hIC r 0 hr.le le_rfl
      have h0 := (hX 0 le_rfl).1
      nlinarith [mul_nonneg hr.le h0]
    have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hzero)
    let a := r/(1-q)
    let c := r/q
    have ha : 0 < a := div_pos hr (sub_pos.mpr (lt_of_le_of_ne hq1 hone))
    have hc : 0 < c := div_pos hr hq'
    have he : a/(a+c) = q := by dsimp [a,c]; field_simp [hzero,sub_ne_zero.mpr (Ne.symm hone)]; ring
    rw [triLaw,if_neg hzero] at hi ⊢
    have hb := integrable_add_measure.mp hi
    rw [integral_add_measure hb.1 hb.2]
    rw [density_integral a ha P,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hq,smul_eq_mul]
    rw [restrict_Ico_eq_restrict_Ioc,← intervalIntegral.integral_of_le hc.le]
    have hh := envelope X P hX hIC hIR a c ha hc
    rw [he] at hh
    change _ + q*P c ≤ r*X c
    have hqc : q*c = r := by dsimp [c]; field_simp
    nlinarith [congrArg (fun u : ℝ => u * X c) hqc]
