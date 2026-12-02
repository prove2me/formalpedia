-- Prove2me | solution 1 for InfoRelaxTS.Gap.remark_6_bernoulli_instance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:51:36.767483+00:00
-- url     : https://prove2.me/submissions/a5602c46-aaef-4045-8e38-39ce66422763

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem rewardLaw_lintegral_exp (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (θ t : ℝ) :
    ∫⁻ r, ENNReal.ofReal (Real.exp (t * r)) ∂(rewardLaw M a θ) =
      ENNReal.ofReal (Real.exp (M.A a (θ + t) - M.A a θ)) := by
  unfold rewardLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have : ∀ r, ((fun r => ENNReal.ofReal (Real.exp (θ * r - M.A a θ))) *
      (fun r => ENNReal.ofReal (Real.exp (t * r)))) r =
      ENNReal.ofReal (Real.exp ((θ + t) * r)) * ENNReal.ofReal (Real.exp (- M.A a θ)) := by
    intro r
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  simp_rw [this]
  rw [lintegral_mul_const _ (by fun_prop), hnorm a (θ + t),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  rfl

theorem rewardLaw_isProb (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K) (θ : ℝ) :
    IsProbabilityMeasure (rewardLaw M a θ) := by
  constructor
  have h := rewardLaw_lintegral_exp M hnorm a θ 0
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul, add_zero,
    sub_self] at h
  simpa using h

theorem rewardLaw_integrable_exp (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (θ t : ℝ) : Integrable (fun r => Real.exp (t * r)) (rewardLaw M a θ) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun r => (Real.exp_pos _).le),
    rewardLaw_lintegral_exp M hnorm]
  exact ENNReal.ofReal_lt_top

theorem rewardLaw_integral_exp (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (θ t : ℝ) : ∫ r, Real.exp (t * r) ∂(rewardLaw M a θ) =
      Real.exp (M.A a (θ + t) - M.A a θ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun r => (Real.exp_pos _).le)
    (by fun_prop), rewardLaw_lintegral_exp M hnorm, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem rewardLaw_mgf (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K) (θ : ℝ) :
    mgf (fun r : ℝ => r) (rewardLaw M a θ) = fun t => Real.exp (M.A a (θ + t) - M.A a θ) := by
  funext t
  exact rewardLaw_integral_exp M hnorm a θ t

theorem rewardLaw_integrable_id (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (θ : ℝ) : Integrable (fun r : ℝ => r) (rewardLaw M a θ) := by
  refine Integrable.mono' ((rewardLaw_integrable_exp M hnorm a θ 1).add
    (rewardLaw_integrable_exp M hnorm a θ (-1))) (by fun_prop) ?_
  refine Filter.Eventually.of_forall fun r => ?_
  simp only [one_mul, neg_mul, Real.norm_eq_abs, Pi.add_apply]
  rcases abs_cases r with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; linarith [Real.add_one_le_exp r, Real.exp_pos (-r)]
  · rw [h]; linarith [Real.add_one_le_exp (-r), Real.exp_pos r]

theorem mu_eq_deriv (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K) (θ : ℝ)
    (hd : DifferentiableAt ℝ (M.A a) θ) : mu M a θ = deriv (M.A a) θ := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun r : ℝ => r) (rewardLaw M a θ)) := by
    have : integrableExpSet (fun r : ℝ => r) (rewardLaw M a θ) = Set.univ := by
      ext t; simp only [integrableExpSet, Set.mem_univ, iff_true]
      exact rewardLaw_integrable_exp M hnorm a θ t
    rw [this, interior_univ]; trivial
  have h1 := deriv_mgf_zero h0
  rw [rewardLaw_mgf M hnorm] at h1
  unfold mu
  rw [← h1]
  have hd' : HasDerivAt (fun t => M.A a (θ + t) - M.A a θ) (deriv (M.A a) θ) 0 := by
    have h2 : HasDerivAt (M.A a) (deriv (M.A a) θ) (θ + 0) := by
      rw [add_zero]; exact hd.hasDerivAt
    have := (h2.comp_const_add θ 0)
    exact this.sub_const (M.A a θ)
  have := (hd'.exp).deriv
  rw [this]
  simp

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

theorem smooth_taylor_upper (A : ℝ → ℝ) (L : ℝ) (hA : ContDiff ℝ 2 A)
    (hL : ∀ θ, deriv (deriv A) θ ≤ L) (x y : ℝ) :
    A y ≤ A x + deriv A x * (y - x) + L / 2 * (y - x) ^ 2 := by
  have h2 := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) A from hA)
  have hd : Differentiable ℝ A := h2.1
  have hd' : Differentiable ℝ (deriv A) := h2.2.2.differentiable one_ne_zero
  set f : ℝ → ℝ := fun x => L * x ^ 2 / 2 - A x with hf
  have hfd : ∀ x, HasDerivAt f (L * x - deriv A x) x := by
    intro x
    have := ((hasDerivAt_pow 2 x).const_mul L).div_const 2 |>.sub (hd x).hasDerivAt
    exact this.congr_deriv (by push_cast; ring)
  have hderiv : deriv f = fun x => L * x - deriv A x := funext fun x => (hfd x).deriv
  have hfd2 : ∀ x, HasDerivAt (deriv f) (L - deriv (deriv A) x) x := by
    intro x
    rw [hderiv]
    have := ((hasDerivAt_id x).const_mul L).sub (hd' x).hasDerivAt
    exact this.congr_deriv (by simp)
  have hconv : ConvexOn ℝ Set.univ f := by
    refine convexOn_univ_of_deriv2_nonneg (fun x => (hfd x).differentiableAt)
      (fun x => (hfd2 x).differentiableAt) (fun x => ?_)
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, (hfd2 x).deriv]
    linarith [hL x]
  -- tangent line inequality f y ≥ f x + f'(x) (y - x)
  have key : f x + (L * x - deriv A x) * (y - x) ≤ f y := by
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have := hconv.le_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) hxy (hfd x)
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      linarith
    · simp
    · have := hconv.slope_le_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) hxy (hfd x)
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      linarith
  simp only [hf] at key
  nlinarith [key]

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem priorMass_pos (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) :
    0 < priorMass M a yb := by
  unfold priorMass
  rw [integral_pos_iff_support_of_nonneg (fun θ => (Real.exp_pos _).le) hp.2]
  have : Function.support (fun θ => Real.exp (yb.1 * θ - yb.2 * M.A a θ)) = Set.univ := by
    ext θ; simp [(Real.exp_pos _).ne']
  rw [this]; simp

theorem prior_isProb (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) :
    IsProbabilityMeasure (prior M a yb) := by
  constructor
  have hZ := priorMass_pos M a yb hp
  unfold prior
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div]; unfold priorMass at hZ ⊢; rw [div_self hZ.ne']; simp
  · exact hp.2.div_const _
  · exact Filter.Eventually.of_forall fun θ => div_nonneg (Real.exp_pos _).le hZ.le

theorem integral_prior (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) (hA : Measurable (M.A a))
    (F : ℝ → ℝ) :
    ∫ θ, F θ ∂(prior M a yb) =
      ∫ θ, Real.exp (yb.1 * θ - yb.2 * M.A a θ) / priorMass M a yb * F θ := by
  unfold prior
  rw [integral_withDensity_eq_integral_toReal_smul (by
      refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ _)
      exact Real.measurable_exp.comp (by fun_prop))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext θ
  rw [ENNReal.toReal_ofReal]
  · rfl
  · exact div_nonneg (Real.exp_pos _).le (by unfold priorMass; exact integral_nonneg fun _ => (Real.exp_pos _).le)

theorem integrable_prior_iff (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) (hA : Measurable (M.A a))
    (F : ℝ → ℝ) : Integrable F (prior M a yb) ↔
      Integrable (fun θ => F θ * (Real.exp (yb.1 * θ - yb.2 * M.A a θ) / priorMass M a yb)) := by
  unfold prior
  rw [integrable_withDensity_iff (by
      refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ _)
      exact Real.measurable_exp.comp (by fun_prop))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have : ∀ θ, (ENNReal.ofReal (Real.exp (yb.1 * θ - yb.2 * M.A a θ) / priorMass M a yb)).toReal
      = Real.exp (yb.1 * θ - yb.2 * M.A a θ) / priorMass M a yb := fun θ =>
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le
      (by unfold priorMass; exact integral_nonneg fun _ => (Real.exp_pos _).le))
  simp_rw [this]

/-- Pointwise shift bound behind (216)–(224). -/
theorem shift_bound (A : ℝ → ℝ) (L ξ ν : ℝ) (hA : ContDiff ℝ 2 A)
    (hL : ∀ θ, deriv (deriv A) θ ≤ L) (hν : 0 < ν) (t θ : ℝ) :
    Real.exp (t * deriv A θ) * Real.exp (ξ * θ - ν * A θ) ≤
      Real.exp (t * ξ / ν + L * t ^ 2 / (2 * ν)) *
        Real.exp (ξ * (θ - t / ν) - ν * A (θ - t / ν)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := smooth_taylor_upper A L hA hL θ (θ - t / ν)
  have e1 : θ - t / ν - θ = -(t / ν) := by ring
  rw [e1] at h
  have h2 : ν * A (θ - t / ν) ≤ ν * A θ - t * deriv A θ + L * t ^ 2 / (2 * ν) := by
    have := mul_le_mul_of_nonneg_left h hν.le
    have e2 : ν * (A θ + deriv A θ * -(t / ν) + L / 2 * (-(t / ν)) ^ 2) =
        ν * A θ - t * deriv A θ + L * t ^ 2 / (2 * ν) := by
      field_simp; ring
    linarith
  have e3 : t * ξ / ν + L * t ^ 2 / (2 * ν) + (ξ * (θ - t / ν) - ν * A (θ - t / ν)) =
      ξ * θ - ν * A (θ - t / ν) + L * t ^ 2 / (2 * ν) := by field_simp; ring
  rw [e3]; linarith

/-- Lemma 5, first part, at an arbitrary proper conjugate belief: exponential moments of `μ_a`. -/
theorem mu_exp_moment (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (t : ℝ) :
    Integrable (fun θ => Real.exp (t * mu M a θ)) (prior M a yb) ∧
    ∫ θ, Real.exp (t * mu M a θ) ∂(prior M a yb) ≤
      Real.exp (t * yb.1 / yb.2 + L * t ^ 2 / (2 * yb.2)) := by
  obtain ⟨hA2, hL⟩ := hsmooth a
  have h2 := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (M.A a) from hA2)
  have hdiff : Differentiable ℝ (M.A a) := h2.1
  have hcont' : Continuous (deriv (M.A a)) := h2.2.2.continuous
  have hAm : Measurable (M.A a) := hdiff.continuous.measurable
  have hmu : mu M a = deriv (M.A a) := funext fun θ => mu_eq_deriv M hnorm a θ (hdiff θ)
  rw [hmu]
  obtain ⟨hν, hgi⟩ := hp
  have hZ := priorMass_pos M a yb ⟨hν, hgi⟩
  set Z := priorMass M a yb
  set C := Real.exp (t * yb.1 / yb.2 + L * t ^ 2 / (2 * yb.2))
  have hshift : Integrable (fun θ => Real.exp (yb.1 * (θ - t / yb.2) - yb.2 * M.A a (θ - t / yb.2))) :=
    hgi.comp_sub_right (t / yb.2)
  have hbound : ∀ θ, Real.exp (t * deriv (M.A a) θ) * Real.exp (yb.1 * θ - yb.2 * M.A a θ) ≤
      C * Real.exp (yb.1 * (θ - t / yb.2) - yb.2 * M.A a (θ - t / yb.2)) :=
    fun θ => shift_bound (M.A a) L yb.1 yb.2 hA2 hL hν t θ
  have hint : Integrable (fun θ => Real.exp (t * deriv (M.A a) θ) * Real.exp (yb.1 * θ - yb.2 * M.A a θ)) := by
    refine Integrable.mono' (hshift.const_mul C) (by fun_prop) ?_
    refine Filter.Eventually.of_forall fun θ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hbound θ
  constructor
  · rw [integrable_prior_iff M a yb hAm]
    have := hint.div_const Z
    refine this.congr (Filter.Eventually.of_forall fun θ => ?_)
    simp only; ring
  · rw [integral_prior M a yb hAm]
    have e : (fun θ => Real.exp (yb.1 * θ - yb.2 * M.A a θ) / Z * Real.exp (t * deriv (M.A a) θ)) =
        fun θ => (Real.exp (t * deriv (M.A a) θ) * Real.exp (yb.1 * θ - yb.2 * M.A a θ)) / Z := by
      funext θ; ring
    rw [e, integral_div, div_le_iff₀ hZ]
    calc ∫ θ, Real.exp (t * deriv (M.A a) θ) * Real.exp (yb.1 * θ - yb.2 * M.A a θ)
        ≤ ∫ θ, C * Real.exp (yb.1 * (θ - t / yb.2) - yb.2 * M.A a (θ - t / yb.2)) :=
          integral_mono hint (hshift.const_mul C) hbound
      _ = C * Z := by
          rw [integral_const_mul]
          congr 1
          exact integral_sub_right_eq_self
            (fun θ => Real.exp (yb.1 * θ - yb.2 * M.A a θ)) (t / yb.2)

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory Set
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem sigmoid_eq (θ : ℝ) : Real.sigmoid θ = Real.exp θ / (1 + Real.exp θ) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have := Real.exp_pos θ
  field_simp
  ring

theorem one_sub_sigmoid (θ : ℝ) : 1 - Real.sigmoid θ = 1 / (1 + Real.exp θ) := by
  rw [sigmoid_eq]
  have := Real.exp_pos θ
  field_simp
  ring

theorem hasDerivAt_logpart (θ : ℝ) :
    HasDerivAt (fun t => Real.log (1 + Real.exp t)) (Real.sigmoid θ) θ := by
  have h1 : HasDerivAt (fun t => 1 + Real.exp t) (Real.exp θ) θ := by
    simpa using (Real.hasDerivAt_exp θ).const_add 1
  have h2 := h1.log (by positivity)
  rw [sigmoid_eq]
  exact h2

theorem deriv_logpart : deriv (fun t => Real.log (1 + Real.exp t)) = Real.sigmoid := by
  funext θ; exact (hasDerivAt_logpart θ).deriv

theorem deriv2_logpart (θ : ℝ) :
    deriv (deriv (fun t => Real.log (1 + Real.exp t))) θ =
      Real.sigmoid θ * (1 - Real.sigmoid θ) := by
  rw [deriv_logpart, Real.deriv_sigmoid]

theorem bern_normalized (M : NEFModel K)
    (hh : ∀ a, M.h a = Measure.dirac 0 + Measure.dirac 1)
    (hA : ∀ a, M.A a = fun θ => Real.log (1 + Real.exp θ)) : IsNormalized M := by
  intro a θ
  rw [hh a, hA a, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [Real.exp_log (by positivity), ← ENNReal.ofReal_add (by norm_num) (Real.exp_pos _).le]

theorem bern_smooth (M : NEFModel K) (hA : ∀ a, M.A a = fun θ => Real.log (1 + Real.exp θ)) :
    IsLSmooth M (1 / 4) := by
  intro a
  rw [hA a]
  refine ⟨?_, fun θ => ?_⟩
  · exact (contDiff_const.add Real.contDiff_exp).log fun t => by positivity
  · rw [deriv2_logpart]
    nlinarith [sq_nonneg (Real.sigmoid θ - 1 / 2)]

theorem bern_sharp (M : NEFModel K) (hA : ∀ a, M.A a = fun θ => Real.log (1 + Real.exp θ))
    (a : Fin K) (L : ℝ) (hL : IsLSmooth M L) : 1 / 4 ≤ L := by
  have := (hL a).2 0
  rw [hA a, deriv2_logpart, Real.sigmoid_zero] at this
  norm_num at this ⊢
  linarith

theorem bern_mu (M : NEFModel K) (hh : ∀ a, M.h a = Measure.dirac 0 + Measure.dirac 1)
    (hA : ∀ a, M.A a = fun θ => Real.log (1 + Real.exp θ)) (a : Fin K) :
    mu M a = Real.sigmoid := by
  funext θ
  have hd : DifferentiableAt ℝ (M.A a) θ := by
    rw [hA a]; exact (hasDerivAt_logpart θ).differentiableAt
  rw [mu_eq_deriv M (bern_normalized M hh hA) a θ hd, hA a, deriv_logpart]

/-- Unnormalized Beta density. -/
noncomputable def betaKer (α β p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then p ^ (α - 1) * (1 - p) ^ (β - 1) else 0

theorem betaKer_sigmoid (ξ ν θ : ℝ) :
    |Real.sigmoid θ * (1 - Real.sigmoid θ)| * betaKer ξ (ν - ξ) (Real.sigmoid θ) =
      Real.exp (ξ * θ - ν * Real.log (1 + Real.exp θ)) := by
  set s := Real.sigmoid θ with hs
  have hs0 : 0 < s := Real.sigmoid_pos θ
  have hs1 : s < 1 := Real.sigmoid_lt_one θ
  have h1s : 0 < 1 - s := by linarith
  rw [betaKer, if_pos ⟨hs0, hs1⟩, abs_of_pos (mul_pos hs0 h1s)]
  have e1 : s * (1 - s) * (s ^ (ξ - 1) * (1 - s) ^ (ν - ξ - 1)) = s ^ ξ * (1 - s) ^ (ν - ξ) := by
    rw [Real.rpow_sub_one hs0.ne', Real.rpow_sub_one h1s.ne']
    field_simp
  rw [e1, Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos h1s, ← Real.exp_add]
  congr 1
  have hl1 : Real.log (1 - s) = - Real.log (1 + Real.exp θ) := by
    rw [hs, one_sub_sigmoid, one_div, Real.log_inv]
  have hl0 : Real.log s = θ - Real.log (1 + Real.exp θ) := by
    rw [hs, sigmoid_eq, Real.log_div (Real.exp_pos θ).ne' (by positivity), Real.log_exp]
  rw [hl0, hl1]
  ring

/-- Change of variables `p = σ(θ)` for the unnormalized conjugate density. -/
theorem bern_map_unnorm (ξ ν : ℝ) :
    (volume.withDensity fun θ => ENNReal.ofReal (Real.exp (ξ * θ - ν * Real.log (1 + Real.exp θ)))).map
        Real.sigmoid =
      volume.withDensity fun p => ENNReal.ofReal (betaKer ξ (ν - ξ) p) := by
  have hσm : Measurable Real.sigmoid := continuous_sigmoid.measurable
  have hbm : Measurable (betaKer ξ (ν - ξ)) :=
    Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
  ext t ht
  rw [Measure.map_apply hσm ht, withDensity_apply _ (hσm ht), withDensity_apply _ ht]
  have himg : Real.sigmoid '' (Real.sigmoid ⁻¹' t) = t ∩ Ioo 0 1 := by
    rw [Set.image_preimage_eq_inter_range, Real.range_sigmoid]
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (hσm ht)
    (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt)
    Real.sigmoid_injective.injOn (fun p => ENNReal.ofReal (betaKer ξ (ν - ξ) p))
  rw [himg] at hcv
  have hzero : ∫⁻ p in t, ENNReal.ofReal (betaKer ξ (ν - ξ) p) =
      ∫⁻ p in t ∩ Ioo 0 1, ENNReal.ofReal (betaKer ξ (ν - ξ) p) := by
    rw [← lintegral_inter_add_diff _ _ measurableSet_Ioo]
    have : ∫⁻ p in t \ Ioo 0 1, ENNReal.ofReal (betaKer ξ (ν - ξ) p) = 0 := by
      refine setLIntegral_eq_zero (ht.diff measurableSet_Ioo) fun p hp => ?_
      have : ¬ (0 < p ∧ p < 1) := hp.2
      simp [betaKer, this]
    rw [this, add_zero]
  rw [hzero, hcv]
  refine setLIntegral_congr_fun (hσm ht) fun θ _ => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have h := Real.hasDerivAt_sigmoid θ
  rw [betaKer_sigmoid]

theorem betaKer_eq (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (p : ℝ) :
    ENNReal.ofReal (betaKer α β p) = ENNReal.ofReal (beta α β) * betaPDF α β p := by
  have hB := beta_pos hα hβ
  rw [betaPDF, ← ENNReal.ofReal_mul hB.le]
  congr 1
  unfold betaKer betaPDFReal
  split_ifs
  · field_simp
  · simp

theorem withDensity_betaKer (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    volume.withDensity (fun p => ENNReal.ofReal (betaKer α β p)) =
      ENNReal.ofReal (beta α β) • betaMeasure α β := by
  have hm : Measurable (betaPDF α β) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal α β)
  simp_rw [betaKer_eq α β hα hβ]
  rw [betaMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  rfl

/-- Remark 6: the conjugate prior of the Bernoulli model induces a Beta law on the mean. -/
theorem bern_prior (M : NEFModel K) (hh : ∀ a, M.h a = Measure.dirac 0 + Measure.dirac 1)
    (hA : ∀ a, M.A a = fun θ => Real.log (1 + Real.exp θ)) (a : Fin K) (ξ ν : ℝ)
    (hξ : 0 < ξ) (hξν : ξ < ν) :
    IsProperPrior M a (ξ, ν) ∧ (prior M a (ξ, ν)).map (mu M a) = betaMeasure ξ (ν - ξ) := by
  have hβ : 0 < ν - ξ := by linarith
  have hB := beta_pos hξ hβ
  set f : ℝ → ℝ := fun θ => Real.exp (ξ * θ - ν * Real.log (1 + Real.exp θ)) with hfdef
  have hfm : Measurable f := Real.measurable_exp.comp (by fun_prop)
  have hσm : Measurable Real.sigmoid := continuous_sigmoid.measurable
  have hU := bern_map_unnorm ξ ν
  rw [withDensity_betaKer ξ (ν - ξ) hξ hβ] at hU
  have hlin : ∫⁻ θ, ENNReal.ofReal (f θ) = ENNReal.ofReal (beta ξ (ν - ξ)) := by
    have h := congrArg (fun μ : Measure ℝ => μ Set.univ) hU
    rw [Measure.map_apply hσm MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    haveI := isProbabilityMeasureBeta hξ hβ
    rw [h, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hfA : ∀ θ, Real.exp ((ξ, ν).1 * θ - (ξ, ν).2 * M.A a θ) = f θ := by
    intro θ; rw [hA a]
  have hint : Integrable f := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun θ => (Real.exp_pos _).le),
      hlin]
    exact ENNReal.ofReal_lt_top
  have hproper : IsProperPrior M a (ξ, ν) := ⟨by linarith, by simp_rw [hfA]; exact hint⟩
  refine ⟨hproper, ?_⟩
  have hmass : priorMass M a (ξ, ν) = beta ξ (ν - ξ) := by
    unfold priorMass
    simp_rw [hfA]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun θ => (Real.exp_pos _).le)
      hfm.aestronglyMeasurable, hlin, ENNReal.toReal_ofReal hB.le]
  have hprior : prior M a (ξ, ν) =
      ENNReal.ofReal (1 / beta ξ (ν - ξ)) • volume.withDensity fun θ => ENNReal.ofReal (f θ) := by
    unfold prior
    rw [hmass, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext θ
    rw [hfA, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hprior, Measure.map_smul, bern_mu M hh hA a, hU, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hB.ne', ENNReal.ofReal_one, one_smul]

end InfoRelaxTS.Gap

open InfoRelaxTS.Gap in
theorem solution {K : ℕ} (M : NEFModel K)
    (hh : ∀ a, M.h a = Measure.dirac 0 + Measure.dirac 1)
    (hA : ∀ a, M.A a = fun θ => Real.log (1 + Real.exp θ)) :
    IsNormalized M ∧ IsLSmooth M (1 / 2) ∧ IsLSmooth M (1 / 4) ∧
    (∀ (a : Fin K) (L : ℝ), IsLSmooth M L → 1 / 4 ≤ L) ∧
    (∀ a, mu M a = Real.sigmoid) ∧
    (∀ a (ξ ν : ℝ), 0 < ξ → ξ < ν →
      IsProperPrior M a (ξ, ν) ∧ (prior M a (ξ, ν)).map (mu M a) = betaMeasure ξ (ν - ξ)) := by
  have h4 := InfoRelaxTS.Gap.bern_smooth M hA
  refine ⟨InfoRelaxTS.Gap.bern_normalized M hh hA, fun a => ⟨(h4 a).1, fun θ => ?_⟩, h4,
    fun a L hL => InfoRelaxTS.Gap.bern_sharp M hA a L hL,
    fun a => InfoRelaxTS.Gap.bern_mu M hh hA a,
    fun a ξ ν hξ hξν => InfoRelaxTS.Gap.bern_prior M hh hA a ξ ν hξ hξν⟩
  have := (h4 a).2 θ
  linarith
