-- Prove2me | solution 1 for InfoRelaxTS.Gap.lemma_6_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:15:12.419381+00:00
-- url     : https://prove2.me/submissions/fd7b0874-7593-484c-ad63-57eba6d7f94c

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting
import Theorems.hex_58.hex_26.Thm_InfoRelaxTS_Gap_lemma_5_mu
import Theorems.hex_0f.hex_25.Thm_InfoRelaxTS_Gap_corollary_3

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

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem h_isFinite (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K) :
    IsFiniteMeasure (M.h a) := by
  constructor
  have := hnorm a 0
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul] at this
  rw [this]; exact ENNReal.ofReal_lt_top

theorem priorMass_nonneg (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) : 0 ≤ priorMass M a yb :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem prior_univ_le_one (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) :
    prior M a yb Set.univ ≤ 1 := by
  by_cases hi : Integrable (fun θ => Real.exp (yb.1 * θ - yb.2 * M.A a θ))
  · have hZ : 0 < priorMass M a yb := by
      unfold priorMass
      rw [integral_pos_iff_support_of_nonneg (fun θ => (Real.exp_pos _).le) hi]
      have : Function.support (fun θ => Real.exp (yb.1 * θ - yb.2 * M.A a θ)) = Set.univ := by
        ext θ; simp [(Real.exp_pos _).ne']
      rw [this]; simp
    unfold prior
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_div]; unfold priorMass at hZ ⊢; rw [div_self hZ.ne']; simp
    · exact hi.div_const _
    · exact Filter.Eventually.of_forall fun θ => div_nonneg (Real.exp_pos _).le hZ.le
  · have hZ : priorMass M a yb = 0 := integral_undef hi
    unfold prior
    rw [hZ]; simp

theorem prior_isFinite (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) :
    IsFiniteMeasure (prior M a yb) :=
  ⟨lt_of_le_of_lt (prior_univ_le_one M a yb) ENNReal.one_lt_top⟩

theorem measurable_priorMass (M : NEFModel K) (a : Fin K) (hA : Measurable (M.A a)) :
    Measurable (fun yb : ℝ × ℝ => priorMass M a yb) := by
  unfold priorMass
  have : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => Real.exp (p.1.1 * p.2 - p.1.2 * M.A a p.2)) :=
    (by fun_prop : Measurable _).stronglyMeasurable
  exact (this.integral_prod_right' (ν := volume)).measurable

theorem measurable_priorDensity (M : NEFModel K) (a : Fin K) (hA : Measurable (M.A a)) :
    Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (Real.exp (p.1.1 * p.2 - p.1.2 * M.A a p.2) / priorMass M a p.1)) := by
  have := measurable_priorMass M a hA
  fun_prop

theorem measurable_prior (M : NEFModel K) (a : Fin K) (hA : Measurable (M.A a)) :
    Measurable (fun yb : ℝ × ℝ => prior M a yb) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  unfold prior
  simp_rw [withDensity_apply _ hs]
  exact (measurable_priorDensity M a hA).lintegral_prod_right'

theorem measurable_rewardLaw (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) : Measurable (fun θ : ℝ => rewardLaw M a θ) := by
  haveI := h_isFinite M hnorm a
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  unfold rewardLaw
  simp_rw [withDensity_apply _ hs]
  have : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (p.1 * p.2 - M.A a p.1))) := by
    fun_prop
  exact this.lintegral_prod_right'

/-- The prior as a kernel from beliefs. -/
noncomputable def priorK (M : NEFModel K) (a : Fin K) (hA : Measurable (M.A a)) :
    Kernel (ℝ × ℝ) ℝ := ⟨fun yb => prior M a yb, measurable_prior M a hA⟩

noncomputable def rewardK (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) : Kernel ℝ ℝ :=
  ⟨fun θ => rewardLaw M a θ, measurable_rewardLaw M hnorm a hA⟩

instance (M : NEFModel K) (a : Fin K) (hA : Measurable (M.A a)) :
    IsFiniteKernel (priorK M a hA) :=
  ⟨⟨1, ENNReal.one_lt_top, fun yb => prior_univ_le_one M a yb⟩⟩

instance (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K) (hA : Measurable (M.A a)) :
    IsMarkovKernel (rewardK M hnorm a hA) :=
  ⟨fun θ => rewardLaw_isProb M hnorm a θ⟩

theorem predLaw_eq_comp (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) :
    predLaw M a yb = (rewardK M hnorm a hA ∘ₖ priorK M a hA) yb := by
  rw [Kernel.comp_apply]; rfl

theorem measurable_predLaw (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) : Measurable (fun yb : ℝ × ℝ => predLaw M a yb) := by
  have : (fun yb : ℝ × ℝ => predLaw M a yb) = fun yb => (rewardK M hnorm a hA ∘ₖ priorK M a hA) yb :=
    funext fun yb => predLaw_eq_comp M hnorm a hA yb
  rw [this]; exact (rewardK M hnorm a hA ∘ₖ priorK M a hA).measurable

theorem predLaw_isFinite (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) : IsFiniteMeasure (predLaw M a yb) := by
  rw [predLaw_eq_comp M hnorm a hA]; infer_instance

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

/-- Unnormalized predictive density (w.r.t. `h_a`) of the next reward, scaled by `1/Z`. -/
noncomputable def predDens (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) (r : ℝ) : ENNReal :=
  ∫⁻ θ, ENNReal.ofReal (Real.exp ((U yb r).1 * θ - (U yb r).2 * M.A a θ) / priorMass M a yb)

theorem conj_identity (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) (r θ : ℝ) :
    Real.exp ((U yb r).1 * θ - (U yb r).2 * M.A a θ) =
      Real.exp (yb.1 * θ - yb.2 * M.A a θ) * Real.exp (θ * r - M.A a θ) := by
  rw [← Real.exp_add]; congr 1; simp only [U]; ring

theorem measurable_predDens (M : NEFModel K) (a : Fin K) (hA : Measurable (M.A a))
    (yb : ℝ × ℝ) : Measurable (predDens M a yb) := by
  unfold predDens
  have : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp ((U yb p.1).1 * p.2 - (U yb p.1).2 * M.A a p.2) / priorMass M a yb)) := by
    simp only [U]; fun_prop
  exact this.lintegral_prod_right'

/-- `∫⁻ Φ d(pred) = ∫⁻ q Φ dh`. -/
theorem lintegral_predLaw (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (Φ : ℝ → ENNReal) (hΦ : Measurable Φ) :
    ∫⁻ r, Φ r ∂(predLaw M a yb) = ∫⁻ r, predDens M a yb r * Φ r ∂(M.h a) := by
  have := h_isFinite M hnorm a
  unfold predLaw
  rw [Measure.lintegral_bind (measurable_rewardLaw M hnorm a hA).aemeasurable hΦ.aemeasurable]
  have hm : Measurable (fun θ => ∫⁻ r, Φ r ∂(rewardLaw M a θ)) :=
    (Measure.measurable_lintegral hΦ).comp (measurable_rewardLaw M hnorm a hA)
  have hdm : Measurable (fun θ => ENNReal.ofReal (Real.exp (yb.1 * θ - yb.2 * M.A a θ) /
      priorMass M a yb)) := by fun_prop
  unfold prior
  rw [lintegral_withDensity_eq_lintegral_mul _ hdm hm]
  simp only [Pi.mul_apply]
  have hin : ∀ θ, ∫⁻ r, Φ r ∂(rewardLaw M a θ) =
      ∫⁻ r, ENNReal.ofReal (Real.exp (θ * r - M.A a θ)) * Φ r ∂(M.h a) := by
    intro θ
    unfold rewardLaw
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hΦ]; rfl
  simp_rw [hin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap (by
    have := measurable_priorMass M a hA
    apply Measurable.aemeasurable
    fun_prop)]
  congr 1; funext r
  unfold predDens
  rw [← lintegral_mul_const _ (by simp only [U]; have := measurable_priorMass M a hA; fun_prop)]
  congr 1; funext θ
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (priorMass_nonneg M a yb)),
    conj_identity]
  congr 2; ring

theorem lintegral_predDens (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) :
    ∫⁻ r, predDens M a yb r ∂(M.h a) = 1 := by
  have := lintegral_predLaw M hnorm a hA yb (fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, one_mul] at this
  rw [← this]
  have := prior_isProb M a yb hp
  have := rewardLaw_isProb M hnorm a
  unfold predLaw
  rw [Measure.bind_apply MeasurableSet.univ (measurable_rewardLaw M hnorm a hA).aemeasurable]
  simp

theorem predDens_lt_top_ae (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) :
    ∀ᵐ r ∂(M.h a), predDens M a yb r < ⊤ :=
  ae_lt_top (measurable_predDens M a hA yb)
    (by rw [lintegral_predDens M hnorm a hA yb hp]; exact ENNReal.one_ne_top)

theorem proper_of_predDens_lt_top (M : NEFModel K) (a : Fin K) (hA : Measurable (M.A a))
    (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (r : ℝ) (hr : predDens M a yb r < ⊤) :
    IsProperPrior M a (U yb r) := by
  have hZ := priorMass_pos M a yb hp
  refine ⟨by simp only [U]; linarith [hp.1], ?_⟩
  have hi : Integrable (fun θ => Real.exp ((U yb r).1 * θ - (U yb r).2 * M.A a θ) /
      priorMass M a yb) := by
    refine ⟨by simp only [U]; fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun θ =>
      div_nonneg (Real.exp_pos _).le hZ.le)]
    exact hr
  have := hi.mul_const (priorMass M a yb)
  refine this.congr (Filter.Eventually.of_forall fun θ => ?_)
  simp only; field_simp

theorem ae_proper_post (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) :
    ∀ᵐ r ∂(predLaw M a yb), IsProperPrior M a (U yb r) := by
  have hN : predLaw M a yb {r | ⊤ ≤ predDens M a yb r} = 0 := by
    have hms : MeasurableSet {r | ⊤ ≤ predDens M a yb r} :=
      measurableSet_le measurable_const (measurable_predDens M a hA yb)
    rw [← lintegral_indicator_one hms, lintegral_predLaw M hnorm a hA yb _
      (measurable_one.indicator hms)]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [predDens_lt_top_ae M hnorm a hA yb hp] with r hr
    have : r ∉ {r | ⊤ ≤ predDens M a yb r} := by simp only [Set.mem_setOf_eq, not_le]; exact hr
    simp only [Set.indicator_of_notMem this, mul_zero, Pi.zero_apply]
  rw [ae_iff]
  refine measure_mono_null (fun r hr => ?_) hN
  simp only [Set.mem_setOf_eq] at hr ⊢
  by_contra hlt
  exact hr (proper_of_predDens_lt_top M a hA yb hp r (not_le.mp hlt))

/-- One-step Bayes mixture: the prior is the predictive mixture of the posteriors. -/
theorem prior_mixture_lintegral (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb)
    (F : ℝ → ENNReal) (hF : Measurable F) :
    ∫⁻ r, (∫⁻ θ, F θ ∂(prior M a (U yb r))) ∂(predLaw M a yb) = ∫⁻ θ, F θ ∂(prior M a yb) := by
  have := h_isFinite M hnorm a
  have hZ := priorMass_pos M a yb hp
  have hΦ : Measurable (fun r => ∫⁻ θ, F θ ∂(prior M a (U yb r))) := by
    refine (Measure.measurable_lintegral hF).comp ((measurable_prior M a hA).comp ?_)
    unfold U; fun_prop
  rw [lintegral_predLaw M hnorm a hA yb _ hΦ]
  -- pointwise identity for a.e. r
  have key : ∀ᵐ r ∂(M.h a), predDens M a yb r * ∫⁻ θ, F θ ∂(prior M a (U yb r)) =
      ∫⁻ θ, ENNReal.ofReal (Real.exp (yb.1 * θ - yb.2 * M.A a θ) / priorMass M a yb) *
        (ENNReal.ofReal (Real.exp (θ * r - M.A a θ)) * F θ) := by
    filter_upwards [predDens_lt_top_ae M hnorm a hA yb hp] with r hr
    have hpr := proper_of_predDens_lt_top M a hA yb hp r hr
    have hZr := priorMass_pos M a (U yb r) hpr
    have hq : predDens M a yb r = ENNReal.ofReal (priorMass M a (U yb r) / priorMass M a yb) := by
      unfold predDens
      rw [← ofReal_integral_eq_lintegral_ofReal (hpr.2.div_const _)
        (Filter.Eventually.of_forall fun θ => div_nonneg (Real.exp_pos _).le hZ.le), integral_div]
      rfl
    rw [hq]
    unfold prior
    rw [lintegral_withDensity_eq_lintegral_mul _ (by
        simp only [U]; have := measurable_priorMass M a hA; fun_prop) hF,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext θ
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hZr.le hZ.le),
      ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ.le)]
    congr 2
    rw [conj_identity]; field_simp
  rw [lintegral_congr_ae key, lintegral_lintegral_swap (by
    have := measurable_priorMass M a hA
    apply Measurable.aemeasurable
    fun_prop)]
  unfold prior
  rw [lintegral_withDensity_eq_lintegral_mul _ (by
      have := measurable_priorMass M a hA; fun_prop) hF]
  congr 1; funext θ
  simp only [Pi.mul_apply]
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x - M.A a θ)) ∂(M.h a) = 1 := by
    have := (rewardLaw_isProb M hnorm a θ).measure_univ
    unfold rewardLaw at this
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const _ (by fun_prop), h1,
    one_mul]

/-- Bochner version of the one-step mixture. -/
theorem prior_mixture_integral (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb)
    (F : ℝ → ℝ) (hF : Measurable F) (hFi : Integrable F (prior M a yb)) :
    (∀ᵐ r ∂(predLaw M a yb), Integrable F (prior M a (U yb r))) ∧
    Integrable (fun r => ∫ θ, F θ ∂(prior M a (U yb r))) (predLaw M a yb) ∧
    ∫ r, (∫ θ, F θ ∂(prior M a (U yb r))) ∂(predLaw M a yb) = ∫ θ, F θ ∂(prior M a yb) := by
  have hpos := prior_mixture_lintegral M hnorm a hA yb hp (fun θ => ENNReal.ofReal (F θ)) (by fun_prop)
  have hneg := prior_mixture_lintegral M hnorm a hA yb hp (fun θ => ENNReal.ofReal (- F θ)) (by fun_prop)
  have hnrm := prior_mixture_lintegral M hnorm a hA yb hp (fun θ => ‖F θ‖ₑ) (by fun_prop)
  have hfin : ∫⁻ θ, ‖F θ‖ₑ ∂(prior M a yb) < ⊤ := hFi.2
  have hpf : ∫⁻ θ, ENNReal.ofReal (F θ) ∂(prior M a yb) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun θ => by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)) hfin
  have hnf : ∫⁻ θ, ENNReal.ofReal (- F θ) ∂(prior M a yb) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun θ => by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)) hfin
  have hmeas : ∀ G : ℝ → ENNReal, Measurable G →
      Measurable (fun r => ∫⁻ θ, G θ ∂(prior M a (U yb r))) := by
    intro G hG
    refine (Measure.measurable_lintegral hG).comp ((measurable_prior M a hA).comp ?_)
    unfold U; fun_prop
  have hae : ∀ᵐ r ∂(predLaw M a yb), ∫⁻ θ, ‖F θ‖ₑ ∂(prior M a (U yb r)) < ⊤ :=
    ae_lt_top (hmeas _ (by fun_prop)) (by rw [hnrm]; exact hfin.ne)
  have hae_int : ∀ᵐ r ∂(predLaw M a yb), Integrable F (prior M a (U yb r)) := by
    filter_upwards [hae] with r hr
    exact ⟨hF.aestronglyMeasurable, hr⟩
  have heq : (fun r => ∫ θ, F θ ∂(prior M a (U yb r))) =ᵐ[predLaw M a yb]
      fun r => (∫⁻ θ, ENNReal.ofReal (F θ) ∂(prior M a (U yb r))).toReal -
        (∫⁻ θ, ENNReal.ofReal (- F θ) ∂(prior M a (U yb r))).toReal := by
    filter_upwards [hae_int] with r hr
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hr
  have hP : Integrable (fun r => (∫⁻ θ, ENNReal.ofReal (F θ) ∂(prior M a (U yb r))).toReal)
      (predLaw M a yb) :=
    integrable_toReal_of_lintegral_ne_top (hmeas _ (by fun_prop)).aemeasurable (by rw [hpos]; exact hpf.ne)
  have hN : Integrable (fun r => (∫⁻ θ, ENNReal.ofReal (- F θ) ∂(prior M a (U yb r))).toReal)
      (predLaw M a yb) :=
    integrable_toReal_of_lintegral_ne_top (hmeas _ (by fun_prop)).aemeasurable (by rw [hneg]; exact hnf.ne)
  refine ⟨hae_int, (hP.sub hN).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub hP hN,
    integral_toReal (hmeas _ (by fun_prop)).aemeasurable
      (ae_lt_top (hmeas _ (by fun_prop)) (by rw [hpos]; exact hpf.ne)),
    integral_toReal (hmeas _ (by fun_prop)).aemeasurable
      (ae_lt_top (hmeas _ (by fun_prop)) (by rw [hneg]; exact hnf.ne)),
    hpos, hneg, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hFi]

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

theorem pi_update_eq_map {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] (a : ι) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    haveI : ∀ i, SigmaFinite (Function.update μ a ν i) := fun i => by
      by_cases h : i = a
      · subst h; simp only [Function.update_self]; infer_instance
      · simp only [Function.update_of_ne h]; infer_instance
    Measure.pi (Function.update μ a ν) =
      ((Measure.pi μ).prod ν).map (fun p : (ι → ℝ) × ℝ => Function.update p.1 a p.2) := by
  haveI : ∀ i, SigmaFinite (Function.update μ a ν i) := fun i => by
    by_cases h : i = a
    · subst h; simp only [Function.update_self]; infer_instance
    · simp only [Function.update_of_ne h]; infer_instance
  have hφ : Measurable (fun p : (ι → ℝ) × ℝ => Function.update p.1 a p.2) := by fun_prop
  refine Measure.pi_eq (μ := Function.update μ a ν) fun s hs => ?_
  rw [Measure.map_apply hφ (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → ℝ) × ℝ => Function.update p.1 a p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s a Set.univ)) ×ˢ (s a) := by
    ext ⟨θ, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h a⟩
      by_cases hi : i = a
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = a
      · subst hi; simpa using h2
      · simpa [Function.update_of_ne hi] using h1 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ (fun i => Function.update μ a ν i (s i)) (Finset.mem_univ a)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hia : i ≠ a := Finset.ne_of_mem_erase hi
  simp [Function.update_of_ne hia]

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem priorLaw_eq_pi (M : NEFModel K) (y : Fin K → ℝ × ℝ)
    (hall : ∀ b, IsProbabilityMeasure (prior M b (y b))) :
    priorLaw M y = Measure.pi (fun b => prior M b (y b)) := by
  unfold priorLaw
  exact Measure.infinitePi_eq_pi _

theorem prior_update_fun (M : NEFModel K) (y : Fin K → ℝ × ℝ) (a : Fin K) (yb : ℝ × ℝ) :
    (fun b => prior M b (Function.update y a yb b)) =
      Function.update (fun b => prior M b (y b)) a (prior M a yb) := by
  funext b
  by_cases h : b = a
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- `∫ g d𝒫(y[a ↦ yb]) = ∫ x, ∫ θ, g(θ[a ↦ x]) d𝒫(y) d𝒫_a(yb)` (lintegral form). -/
theorem lintegral_priorLaw_update (M : NEFModel K) (y : Fin K → ℝ × ℝ)
    (hall : ∀ b, IsProbabilityMeasure (prior M b (y b))) (a : Fin K) (yb : ℝ × ℝ)
    (hyb : IsProbabilityMeasure (prior M a yb)) (g : (Fin K → ℝ) → ENNReal) (hg : Measurable g) :
    ∫⁻ θ, g θ ∂(priorLaw M (Function.update y a yb)) =
      ∫⁻ x, (∫⁻ θ, g (Function.update θ a x) ∂(priorLaw M y)) ∂(prior M a yb) := by
  have hall' : ∀ b, IsProbabilityMeasure (prior M b (Function.update y a yb b)) := by
    intro b; by_cases h : b = a
    · subst h; simpa using hyb
    · simpa [Function.update_of_ne h] using hall b
  rw [priorLaw_eq_pi M _ hall', priorLaw_eq_pi M y hall, prior_update_fun,
    pi_update_eq_map (fun b => prior M b (y b)) a (prior M a yb),
    lintegral_map hg (by fun_prop), lintegral_prod_symm _ (by fun_prop)]

theorem integral_priorLaw_update (M : NEFModel K) (y : Fin K → ℝ × ℝ)
    (hall : ∀ b, IsProbabilityMeasure (prior M b (y b))) (a : Fin K) (yb : ℝ × ℝ)
    (hyb : IsProbabilityMeasure (prior M a yb)) (g : (Fin K → ℝ) → ℝ) (hg : Measurable g)
    (hgi : Integrable g (priorLaw M (Function.update y a yb))) :
    Integrable (fun x => ∫ θ, g (Function.update θ a x) ∂(priorLaw M y)) (prior M a yb) ∧
    ∫ θ, g θ ∂(priorLaw M (Function.update y a yb)) =
      ∫ x, (∫ θ, g (Function.update θ a x) ∂(priorLaw M y)) ∂(prior M a yb) := by
  have hall' : ∀ b, IsProbabilityMeasure (prior M b (Function.update y a yb b)) := by
    intro b; by_cases h : b = a
    · subst h; simpa using hyb
    · simpa [Function.update_of_ne h] using hall b
  rw [priorLaw_eq_pi M _ hall', prior_update_fun,
    pi_update_eq_map (fun b => prior M b (y b)) a (prior M a yb)] at hgi
  have hφ : Measurable (fun p : (Fin K → ℝ) × ℝ => Function.update p.1 a p.2) := by fun_prop
  have hgi' := (integrable_map_measure hg.aestronglyMeasurable hφ.aemeasurable).mp hgi
  rw [priorLaw_eq_pi M _ hall', priorLaw_eq_pi M y hall, prior_update_fun,
    pi_update_eq_map (fun b => prior M b (y b)) a (prior M a yb),
    integral_map hφ.aemeasurable hg.aestronglyMeasurable]
  refine ⟨hgi'.integral_prod_right, ?_⟩
  exact integral_prod_symm _ hgi'

/-- Mixture identity for the joint prior: updating arm `a` with a predictive draw. -/
theorem priorLaw_mixture (M : NEFModel K) (hnorm : IsNormalized M)
    (hA : ∀ b, Measurable (M.A b)) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (a : Fin K) (g : (Fin K → ℝ) → ℝ) (hg : Measurable g) (hgi : Integrable g (priorLaw M y)) :
    (∀ᵐ r ∂(predLaw M a (y a)), Integrable g (priorLaw M (Function.update y a (U (y a) r)))) ∧
    Integrable (fun r => ∫ θ, g θ ∂(priorLaw M (Function.update y a (U (y a) r))))
      (predLaw M a (y a)) ∧
    ∫ r, (∫ θ, g θ ∂(priorLaw M (Function.update y a (U (y a) r)))) ∂(predLaw M a (y a)) =
      ∫ θ, g θ ∂(priorLaw M y) := by
  have hprob : ∀ b, IsProbabilityMeasure (prior M b (y b)) := fun b => prior_isProb M b (y b) (hall b)
  have hP : IsProbabilityMeasure (priorLaw M y) := by unfold priorLaw; infer_instance
  set P := priorLaw M y
  have hself : Function.update y a (y a) = y := Function.update_eq_self a y
  -- the reduced functions
  set G : ℝ → ℝ := fun x => ∫ θ, g (Function.update θ a x) ∂P with hGdef
  set Gn : ℝ → ENNReal := fun x => ∫⁻ θ, ‖g (Function.update θ a x)‖ₑ ∂P with hGndef
  have hφ : Measurable (fun p : (Fin K → ℝ) × ℝ => Function.update p.1 a p.2) := by fun_prop
  have hGm : Measurable G := by
    have : StronglyMeasurable (fun p : (Fin K → ℝ) × ℝ => g (Function.update p.1 a p.2)) :=
      (hg.comp hφ).stronglyMeasurable
    exact (this.integral_prod_left (μ := P)).measurable
  have hGnm : Measurable Gn := by
    have : Measurable (fun p : (Fin K → ℝ) × ℝ => ‖g (Function.update p.1 a p.2)‖ₑ) := by
      fun_prop
    exact this.lintegral_prod_left'
  -- at y itself
  have h0 := integral_priorLaw_update M y hprob a (y a) (hprob a) g hg (by rwa [hself])
  rw [hself] at h0
  obtain ⟨hGi, hGeq⟩ := h0
  have hnorm0 := lintegral_priorLaw_update M y hprob a (y a) (hprob a) (fun θ => ‖g θ‖ₑ)
    (by fun_prop)
  rw [hself] at hnorm0
  -- mixture on Gn
  have hmixN := prior_mixture_lintegral M hnorm a (hA a) (y a) (hall a) Gn hGnm
  have hfinN : ∫⁻ x, Gn x ∂(prior M a (y a)) < ⊤ := by
    rw [← hnorm0]; exact hgi.2
  have hmeasN : Measurable (fun r => ∫⁻ x, Gn x ∂(prior M a (U (y a) r))) := by
    refine (Measure.measurable_lintegral hGnm).comp ((measurable_prior M a (hA a)).comp ?_)
    unfold U; fun_prop
  have haeN : ∀ᵐ r ∂(predLaw M a (y a)), ∫⁻ x, Gn x ∂(prior M a (U (y a) r)) < ⊤ :=
    ae_lt_top hmeasN (by rw [hmixN]; exact hfinN.ne)
  have hpost := ae_proper_post M hnorm a (hA a) (y a) (hall a)
  have hint_ae : ∀ᵐ r ∂(predLaw M a (y a)),
      Integrable g (priorLaw M (Function.update y a (U (y a) r))) := by
    filter_upwards [haeN, hpost] with r hr hpr
    have hpp := prior_isProb M a _ hpr
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    show ∫⁻ θ, ‖g θ‖ₑ ∂_ < ⊤
    rw [lintegral_priorLaw_update M y hprob a _ hpp (fun θ => ‖g θ‖ₑ) (by fun_prop)]
    exact hr
  -- mixture on G
  obtain ⟨-, hGint, hGmix⟩ := prior_mixture_integral M hnorm a (hA a) (y a) (hall a) G hGm hGi
  have heq : (fun r => ∫ θ, g θ ∂(priorLaw M (Function.update y a (U (y a) r)))) =ᵐ[predLaw M a (y a)]
      fun r => ∫ x, G x ∂(prior M a (U (y a) r)) := by
    filter_upwards [hint_ae, hpost] with r hr hpr
    have hpp := prior_isProb M a _ hpr
    exact (integral_priorLaw_update M y hprob a _ hpp g hg hr).2
  refine ⟨hint_ae, hGint.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, hGmix, hGeq]

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem ae_zero_of_subgaussian_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : HasSubgaussianMGF X 0 μ) (hXi : Integrable X μ)
    (hmean : ∫ ω, X ω ∂μ = 0) : X =ᵐ[μ] 0 := by
  have h1 : ∫ ω, Real.exp (1 * X ω) ∂μ ≤ 1 := by
    have := hX.mgf_le 1; simpa [mgf] using this
  have hint := hX.integrable_exp_mul 1
  -- `e^x - 1 - x ≥ 0` with zero integral
  have hnn : ∀ ω, 0 ≤ Real.exp (1 * X ω) - 1 - X ω := fun ω => by
    simp only [one_mul]; linarith [Real.add_one_le_exp (X ω)]
  have hi2 : Integrable (fun ω => Real.exp (1 * X ω) - 1 - X ω) μ :=
    (hint.sub (integrable_const 1)).sub hXi
  have hzero : ∫ ω, (Real.exp (1 * X ω) - 1 - X ω) ∂μ = 0 := by
    apply le_antisymm
    · have e1 := integral_sub (hint.sub (integrable_const 1)) hXi
      have e2 := integral_sub hint (integrable_const (1:ℝ) (μ := μ))
      simp only [Pi.sub_apply] at e1 e2
      rw [e1, e2, hmean]
      simp only [one_mul] at h1
      simp only [one_mul, integral_const, smul_eq_mul, mul_one, probReal_univ]
      linarith
    · exact integral_nonneg hnn
  have hae := (integral_eq_zero_iff_of_nonneg hnn hi2).mp hzero
  filter_upwards [hae] with ω hω
  simp only [Pi.zero_apply, one_mul] at hω ⊢
  by_contra hne
  have := Real.add_one_lt_exp hne
  linarith

/-- Error term of one arm: `𝔼[(μ_a − μ̄_a − cσ)^+] ≤ (σ/c) e^{−c²/2}` with `σ = √(L/ν)`. -/
theorem err_bound (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (c : ℝ) (hc : 0 < c) :
    Integrable (fun θ => max (mu M a θ - muBar M a yb - c * Real.sqrt (L / yb.2)) 0)
      (prior M a yb) ∧
    ∫ θ, max (mu M a θ - muBar M a yb - c * Real.sqrt (L / yb.2)) 0 ∂(prior M a yb) ≤
      Real.sqrt (L / yb.2) / c * Real.exp (-c ^ 2 / 2) := by
  obtain ⟨hprob, hmi, -, hsg⟩ := lemma_5_mu M L hnorm hsmooth a yb hp
  have hint : Integrable (fun θ => max (mu M a θ - muBar M a yb - c * Real.sqrt (L / yb.2)) 0)
      (prior M a yb) := (hmi.sub (integrable_const _)).sub (integrable_const _) |>.sup (integrable_const 0)
  refine ⟨hint, ?_⟩
  have hν := hp.1
  by_cases hL : 0 < L
  · set σ := Real.sqrt (L / yb.2)
    have hσ : 0 < σ := Real.sqrt_pos.mpr (div_pos hL hν)
    have hsg' : HasSubgaussianMGF (fun θ => mu M a θ - ∫ x, mu M a x ∂(prior M a yb))
        ⟨σ ^ 2, sq_nonneg σ⟩ (prior M a yb) := by
      have he : (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) = Real.toNNReal (L / yb.2) := by
        apply NNReal.eq
        show σ ^ 2 = (Real.toNNReal (L / yb.2) : ℝ)
        rw [Real.coe_toNNReal _ (div_pos hL hν).le, Real.sq_sqrt (div_pos hL hν).le]
      rw [he]; exact hsg
    have := (corollary_3 (prior M a yb) (mu M a) σ hσ hsg').2 c hc
    have e : ∀ θ, mu M a θ - muBar M a yb - c * σ = mu M a θ - ((∫ x, mu M a x ∂(prior M a yb)) + c * σ) := by
      intro θ; unfold muBar; ring
    simp_rw [e]; exact this
  · push Not at hL
    have hs0 : Real.sqrt (L / yb.2) = 0 := Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg hL hν.le)
    have h0 : Real.toNNReal (L / yb.2) = 0 := Real.toNNReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hL hν.le)
    rw [h0] at hsg
    have hae := ae_zero_of_subgaussian_zero (prior M a yb) _ hsg (hmi.sub (integrable_const _))
      (by rw [integral_sub hmi (integrable_const _)]; unfold muBar; simp)
    rw [hs0]
    simp only [mul_zero, sub_zero, zero_div, zero_mul]
    rw [integral_eq_zero_of_ae]
    filter_upwards [hae] with θ hθ
    simp only [Pi.zero_apply] at hθ ⊢
    rw [hθ]; simp

theorem maxArm_eq_sel [NeZero K] (sel : (Fin K → ℝ) → Fin K) (hsel : IsArgmaxSel sel)
    (f : Fin K → ℝ) : maxArm f = f (sel f) := by
  unfold maxArm
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a _ => hsel f a
  · exact Finset.le_sup' f (Finset.mem_univ _)

theorem measurable_mu (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) : Measurable (mu M a) := by
  obtain ⟨hA2, -⟩ := hsmooth a
  have h2 := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (M.A a) from hA2)
  have hmu : mu M a = deriv (M.A a) := funext fun θ => mu_eq_deriv M hnorm a θ (h2.1 θ)
  rw [hmu]; exact h2.2.2.continuous.measurable

theorem measurable_maxArm [NeZero K] : Measurable (fun f : Fin K → ℝ => maxArm f) := by
  unfold maxArm
  have := Finset.measurable_sup' (δ := Fin K → ℝ) (s := (Finset.univ : Finset (Fin K)))
    Finset.univ_nonempty (f := fun a (g : Fin K → ℝ) => g a) (fun a _ => measurable_pi_apply a)
  convert this using 1
  funext g; simp [Finset.sup'_apply]

/-- Integrability of `θ ↦ max_a μ_a(θ_a)` and of `Σ_a |μ_a(θ_a)|` under a proper joint prior. -/
theorem integrable_maxArm_mu [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) :
    Integrable (fun θ : Fin K → ℝ => maxArm (fun b => mu M b (θ b))) (priorLaw M y) ∧
    Integrable (fun θ : Fin K → ℝ => ∑ b, |mu M b (θ b)|) (priorLaw M y) := by
  have hprob : ∀ b, IsProbabilityMeasure (prior M b (y b)) := fun b =>
    (lemma_5_mu M L hnorm hsmooth b (y b) (hall b)).1
  rw [priorLaw_eq_pi M y hprob]
  have hb : ∀ b, Integrable (fun θ : Fin K → ℝ => mu M b (θ b)) (Measure.pi fun b => prior M b (y b)) :=
    fun b => integrable_comp_eval (lemma_5_mu M L hnorm hsmooth b (y b) (hall b)).2.1
  have hsum : Integrable (fun θ : Fin K → ℝ => ∑ b, |mu M b (θ b)|) (Measure.pi fun b => prior M b (y b)) :=
    integrable_finset_sum _ fun b _ => (hb b).abs
  refine ⟨Integrable.mono' hsum ?_ ?_, hsum⟩
  · exact (measurable_maxArm.comp (measurable_pi_lambda _ fun b =>
      (measurable_mu M L hnorm hsmooth b).comp (measurable_pi_apply b))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ => ?_
    rw [Real.norm_eq_abs]
    unfold maxArm
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b => mu M b (θ b))
    rw [ha]
    exact Finset.single_le_sum (f := fun b => |mu M b (θ b)|) (fun b _ => abs_nonneg _)
      (Finset.mem_univ a)

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem priorLaw_apply_eq (M : NEFModel K) (y : Fin K → ℝ × ℝ) (S : Set (Fin K → ℝ)) :
    priorLaw M y S = if ∀ b, prior M b (y b) Set.univ = 1 then
      Measure.pi (fun b => prior M b (y b)) S else 0 := by
  by_cases h : ∀ b, prior M b (y b) Set.univ = 1
  · have hp : ∀ b, IsProbabilityMeasure (prior M b (y b)) := fun b => ⟨h b⟩
    rw [if_pos h, priorLaw_eq_pi M y hp]
  · rw [if_neg h]
    have hp : ¬ ∀ b, IsProbabilityMeasure (prior M b (y b)) := fun h' => h fun b => (h' b).measure_univ
    unfold priorLaw Measure.infinitePi
    rw [dif_neg hp]; rfl

theorem measurable_pi_prior (M : NEFModel K) (hA : ∀ b, Measurable (M.A b)) :
    Measurable (fun y : Fin K → ℝ × ℝ => Measure.pi (fun b => prior M b (y b))) := by
  have hfin : ∀ y : Fin K → ℝ × ℝ, IsFiniteMeasure (Measure.pi (fun b => prior M b (y b))) := by
    intro y
    haveI := fun b => prior_isFinite M b (y b)
    infer_instance
  haveI : ∀ (b : Fin K) (yb : ℝ × ℝ), IsFiniteMeasure (prior M b yb) :=
    fun b yb => prior_isFinite M b yb
  refine Measurable.measure_of_isPiSystem (S := Set.pi Set.univ '' Set.pi Set.univ
      fun _ => {s : Set ℝ | MeasurableSet s}) generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_setOf_eq, true_implies] at ht
    simp_rw [Measure.pi_pi]
    refine Finset.measurable_prod _ fun b _ => ?_
    exact (Measure.measurable_coe (ht b)).comp ((measurable_prior M b (hA b)).comp (measurable_pi_apply b))
  · have : (fun y : Fin K → ℝ × ℝ => Measure.pi (fun b => prior M b (y b)) Set.univ) =
        fun y => ∏ b, prior M b (y b) Set.univ := by
      funext y; rw [← Set.pi_univ, Measure.pi_pi]
    rw [this]
    refine Finset.measurable_prod _ fun b _ => ?_
    exact (Measure.measurable_coe MeasurableSet.univ).comp
      ((measurable_prior M b (hA b)).comp (measurable_pi_apply b))

theorem measurable_priorLaw_apply (M : NEFModel K) (hA : ∀ b, Measurable (M.A b))
    (S : Set (Fin K → ℝ)) (hS : MeasurableSet S) :
    Measurable (fun y : Fin K → ℝ × ℝ => priorLaw M y S) := by
  simp_rw [priorLaw_apply_eq]
  refine Measurable.ite ?_ ((Measure.measurable_coe hS).comp (measurable_pi_prior M hA))
    measurable_const
  have : {y : Fin K → ℝ × ℝ | ∀ b, prior M b (y b) Set.univ = 1} =
      ⋂ b, (fun y : Fin K → ℝ × ℝ => prior M b (y b) Set.univ) ⁻¹' {1} := by
    ext y; simp
  rw [this]
  exact MeasurableSet.iInter fun b => ((Measure.measurable_coe MeasurableSet.univ).comp
    ((measurable_prior M b (hA b)).comp (measurable_pi_apply b))) (measurableSet_singleton 1)

theorem measurable_muBar (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) : Measurable (fun yb : ℝ × ℝ => muBar M a yb) := by
  have hA : Measurable (M.A a) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A a) from (hsmooth a).1)).1.continuous.measurable
  have hmu := measurable_mu M L hnorm hsmooth a
  unfold muBar
  simp_rw [integral_prior M a _ hA]
  have := measurable_priorMass M a hA
  have hm : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
      Real.exp (p.1.1 * p.2 - p.1.2 * M.A a p.2) / priorMass M a p.1 * mu M a p.2) :=
    (by fun_prop : Measurable _).stronglyMeasurable
  exact (hm.integral_prod_right' (ν := volume)).measurable

/-- The predictive law of arm `a` as a kernel from the belief vector. -/
noncomputable def predKy (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) : Kernel (Fin K → ℝ × ℝ) ℝ :=
  (rewardK M hnorm a hA ∘ₖ priorK M a hA).comap (fun y => y a) (measurable_pi_apply a)

instance (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K) (hA : Measurable (M.A a)) :
    IsFiniteKernel (predKy M hnorm a hA) := by
  unfold predKy; infer_instance

theorem predKy_apply (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (y : Fin K → ℝ × ℝ) :
    predKy M hnorm a hA y = predLaw M a (y a) := by
  unfold predKy; rw [Kernel.comap_apply, predLaw_eq_comp M hnorm a hA]

theorem measurable_V (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (p : Policy K) (hp : ∀ n a, Measurable (fun y => (p n y {a}).toReal)) (n : ℕ) :
    Measurable (fun y => V M p n y) := by
  have hA : ∀ b, Measurable (M.A b) := fun b => (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A b) from (hsmooth b).1)).1.continuous.measurable
  induction n with
  | zero => simp only [V]; exact measurable_const
  | succ n ih =>
    simp only [V]
    refine Finset.measurable_sum _ fun a _ => ?_
    refine (hp (n + 1) a).mul (((measurable_muBar M L hnorm hsmooth a).comp (measurable_pi_apply a)).add ?_)
    have hjoint : StronglyMeasurable (fun q : (Fin K → ℝ × ℝ) × ℝ =>
        V M p n (Function.update q.1 a (U (q.1 a) q.2))) := by
      refine (ih.comp ?_).stronglyMeasurable
      unfold U
      fun_prop
    have := hjoint.integral_kernel_prod_right' (κ := predKy M hnorm a (hA a))
    simp_rw [predKy_apply] at this
    exact this.measurable

theorem measurable_tsPol (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (sel : (Fin K → ℝ) → Fin K) (hsel_meas : Measurable sel) (n : ℕ) (a : Fin K) :
    Measurable (fun y => (tsPol M sel n y {a}).toReal) := by
  have hA : ∀ b, Measurable (M.A b) := fun b => (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A b) from (hsmooth b).1)).1.continuous.measurable
  have hAs : Measurable (fun θ : Fin K → ℝ => sel fun b => mu M b (θ b)) :=
    hsel_meas.comp (measurable_pi_lambda _ fun b =>
      (measurable_mu M L hnorm hsmooth b).comp (measurable_pi_apply b))
  unfold tsPol
  simp_rw [Measure.map_apply hAs (measurableSet_singleton a)]
  exact (measurable_priorLaw_apply M hA _ (hAs (measurableSet_singleton a))).ennreal_toReal

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

/-- The law of the i.i.d. reward sequence of arm `a` given `θ_a = θ`. -/
noncomputable def rewSeq (M : NEFModel K) (a : Fin K) (θ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => rewardLaw M a θ

/-- Partial sum of the first `n` rewards. -/
def Ssum (n : ℕ) (r : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range n, r i

theorem measurable_Ssum (n : ℕ) : Measurable (Ssum n) := by
  unfold Ssum; fun_prop

theorem rewSeq_isProb (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K) (θ : ℝ) :
    IsProbabilityMeasure (rewSeq M a θ) := by
  haveI := rewardLaw_isProb M hnorm a
  unfold rewSeq; infer_instance

theorem lintegral_exp_Ssum (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (θ t : ℝ) (n : ℕ) :
    ∫⁻ r, ENNReal.ofReal (Real.exp (t * Ssum n r)) ∂(rewSeq M a θ) =
      ENNReal.ofReal (Real.exp (n * (M.A a (θ + t) - M.A a θ))) := by
  haveI := rewardLaw_isProb M hnorm a
  have hX : iIndepFun (fun i (r : ℕ → ℝ) => ENNReal.ofReal (Real.exp (t * r i))) (rewSeq M a θ) :=
    iIndepFun_infinitePi (X := fun _ x => ENNReal.ofReal (Real.exp (t * x))) (fun _ => by fun_prop)
  have e : ∀ r : ℕ → ℝ, ENNReal.ofReal (Real.exp (t * Ssum n r)) =
      ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (t * r i)) := by
    intro r
    unfold Ssum
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  simp_rw [e]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hX (fun i => by fun_prop)]
  have hi : ∀ i, ∫⁻ r, ENNReal.ofReal (Real.exp (t * r i)) ∂(rewSeq M a θ) =
      ENNReal.ofReal (Real.exp (M.A a (θ + t) - M.A a θ)) := by
    intro i
    rw [← rewardLaw_lintegral_exp M hnorm a θ t]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => rewardLaw M a θ) i).lintegral_comp
      (f := fun x => ENNReal.ofReal (Real.exp (t * x))) (by fun_prop)
  simp_rw [hi]
  rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← Real.exp_nat_mul]

theorem integrable_exp_Ssum (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (θ t : ℝ) (n : ℕ) :
    Integrable (fun r => Real.exp (t * Ssum n r)) (rewSeq M a θ) := by
  have hm := measurable_Ssum n
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun r => (Real.exp_pos _).le),
    lintegral_exp_Ssum M hnorm]
  exact ENNReal.ofReal_lt_top

theorem integral_exp_Ssum (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (θ t : ℝ) (n : ℕ) :
    ∫ r, Real.exp (t * Ssum n r) ∂(rewSeq M a θ) =
      Real.exp (n * (M.A a (θ + t) - M.A a θ)) := by
  have hm := measurable_Ssum n
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun r => (Real.exp_pos _).le)
    (by fun_prop), lintegral_exp_Ssum M hnorm, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- After `n` observations of arm `a` (any true parameter `θ`), the conjugate posterior of a proper
prior is proper almost surely. -/
theorem ae_proper_Ssum (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (θ : ℝ) (n : ℕ) :
    ∀ᵐ r ∂(rewSeq M a θ), IsProperPrior M a (yb.1 + Ssum n r, yb.2 + n) := by
  haveI := rewSeq_isProb M hnorm a θ
  have hS := measurable_Ssum n
  set G : (ℕ → ℝ) → ENNReal := fun r =>
    ∫⁻ θ', ENNReal.ofReal (Real.exp ((yb.1 + Ssum n r) * θ' - (yb.2 + n) * M.A a θ')) with hG
  have hGm : Measurable G := by
    have : Measurable (Function.uncurry fun (r : ℕ → ℝ) (θ' : ℝ) =>
        ENNReal.ofReal (Real.exp ((yb.1 + Ssum n r) * θ' - (yb.2 + n) * M.A a θ'))) := by
      simp only [Function.uncurry_def]; fun_prop
    exact this.lintegral_prod_right'
  -- weighted integral
  have key : ∫⁻ r, G r * ENNReal.ofReal (Real.exp (-θ * Ssum n r)) ∂(rewSeq M a θ) =
      ENNReal.ofReal (Real.exp (-(n * M.A a θ))) *
        ∫⁻ θ', ENNReal.ofReal (Real.exp (yb.1 * θ' - yb.2 * M.A a θ')) := by
    have e1 : ∀ r, G r * ENNReal.ofReal (Real.exp (-θ * Ssum n r)) =
        ∫⁻ θ', ENNReal.ofReal (Real.exp (yb.1 * θ' - (yb.2 + n) * M.A a θ')) *
          ENNReal.ofReal (Real.exp ((θ' - θ) * Ssum n r)) := by
      intro r
      rw [hG, ← lintegral_mul_const _ (by fun_prop)]
      refine lintegral_congr fun θ' => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    simp_rw [e1]
    rw [lintegral_lintegral_swap (by
      have : Measurable (Function.uncurry fun (r : ℕ → ℝ) (θ' : ℝ) =>
          ENNReal.ofReal (Real.exp (yb.1 * θ' - (yb.2 + n) * M.A a θ')) *
            ENNReal.ofReal (Real.exp ((θ' - θ) * Ssum n r))) := by
        simp only [Function.uncurry_def]; fun_prop
      exact this.aemeasurable)]
    have e2 : ∀ θ', ∫⁻ r, ENNReal.ofReal (Real.exp (yb.1 * θ' - (yb.2 + n) * M.A a θ')) *
          ENNReal.ofReal (Real.exp ((θ' - θ) * Ssum n r)) ∂(rewSeq M a θ) =
        ENNReal.ofReal (Real.exp (-(n * M.A a θ))) *
          ENNReal.ofReal (Real.exp (yb.1 * θ' - yb.2 * M.A a θ')) := by
      intro θ'
      rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_Ssum M hnorm,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      congr 2; ring_nf
    simp_rw [e2]
    rw [lintegral_const_mul _ (by fun_prop)]
  have hfin : ∫⁻ r, G r * ENNReal.ofReal (Real.exp (-θ * Ssum n r)) ∂(rewSeq M a θ) < ⊤ := by
    rw [key]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact hp.2.lintegral_lt_top
  have hae := ae_lt_top' (by fun_prop) hfin.ne
  filter_upwards [hae] with r hr
  refine ⟨by have := hp.1; positivity, ?_⟩
  have hGr : G r < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp hr with h | h | h
    · exact h.1
    · rw [h]; exact ENNReal.zero_lt_top
    · exact absurd h (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun r => (Real.exp_pos _).le)]
  exact hGr

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem measurable_piRew (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (s : Finset ℕ) :
    Measurable (fun θ : ℝ => Measure.pi (fun _ : s => rewardLaw M a θ)) := by
  haveI := rewardLaw_isProb M hnorm a
  refine Measurable.measure_of_isPiSystem (S := Set.pi Set.univ '' Set.pi Set.univ
      fun _ => {t : Set ℝ | MeasurableSet t}) generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_setOf_eq, true_implies] at ht
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (ht i)).comp (measurable_rewardLaw M hnorm a hA)
  · simp_rw [measure_univ]; exact measurable_const

theorem measurable_rewSeq (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) : Measurable (fun θ : ℝ => rewSeq M a θ) := by
  haveI := rewardLaw_isProb M hnorm a
  haveI : ∀ θ, IsProbabilityMeasure (rewSeq M a θ) := rewSeq_isProb M hnorm a
  refine Measurable.measure_of_isPiSystem (S := measurableCylinders (fun _ : ℕ => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro S hS
    rw [mem_measurableCylinders] at hS
    obtain ⟨s, T, hT, rfl⟩ := hS
    have e : (fun θ : ℝ => rewSeq M a θ (cylinder s T)) =
        fun θ => Measure.pi (fun _ : s => rewardLaw M a θ) T := by
      funext θ
      exact Measure.infinitePi_cylinder (μ := fun _ : ℕ => rewardLaw M a θ) hT
    rw [e]
    exact (Measure.measurable_coe hT).comp (measurable_piRew M hnorm a hA s)
  · simp_rw [measure_univ]; exact measurable_const

/-- The kernel `θ ↦ δ_θ ⊗ (rewardLaw θ)^ℕ`. -/
noncomputable def armK (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) : Kernel ℝ (ℝ × (ℕ → ℝ)) :=
  Kernel.deterministic id measurable_id ×ₖ ⟨fun θ => rewSeq M a θ, measurable_rewSeq M hnorm a hA⟩

theorem armK_apply (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (θ : ℝ) :
    armK M hnorm a hA θ = (Measure.dirac θ).prod (rewSeq M a θ) := by
  haveI : IsMarkovKernel (⟨fun θ => rewSeq M a θ, measurable_rewSeq M hnorm a hA⟩ :
      Kernel ℝ (ℕ → ℝ)) := ⟨fun θ => rewSeq_isProb M hnorm a θ⟩
  unfold armK
  rw [Kernel.prod_apply, Kernel.deterministic_apply]
  rfl

theorem measurable_armKfun (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) :
    Measurable (fun θ : ℝ => (Measure.dirac θ).prod (rewSeq M a θ)) := by
  have : (fun θ : ℝ => (Measure.dirac θ).prod (rewSeq M a θ)) = fun θ => armK M hnorm a hA θ := by
    funext θ; rw [armK_apply]
  rw [this]; exact (armK M hnorm a hA).measurable

theorem lintegral_armLaw (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (f : ℝ × (ℕ → ℝ) → ENNReal) (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(armLaw M a yb) = ∫⁻ θ, ∫⁻ r, f (θ, r) ∂(rewSeq M a θ) ∂(prior M a yb) := by
  haveI : ∀ θ, IsProbabilityMeasure (rewSeq M a θ) := rewSeq_isProb M hnorm a
  show ∫⁻ ω, f ω ∂((prior M a yb).bind fun θ => (Measure.dirac θ).prod (rewSeq M a θ)) = _
  rw [Measure.lintegral_bind (measurable_armKfun M hnorm a hA).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun θ => ?_
  rw [Measure.dirac_prod, lintegral_map hf measurable_prodMk_left]

theorem armLaw_apply (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (S : Set (ℝ × (ℕ → ℝ))) (hS : MeasurableSet S) :
    armLaw M a yb S = ∫⁻ θ, rewSeq M a θ (Prod.mk θ ⁻¹' S) ∂(prior M a yb) := by
  rw [← lintegral_indicator_one hS, lintegral_armLaw M hnorm a hA yb _
    (measurable_one.indicator hS)]
  refine lintegral_congr fun θ => ?_
  rw [← lintegral_indicator_one (measurable_prodMk_left hS)]
  rfl

theorem armLaw_isProb (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) :
    IsProbabilityMeasure (armLaw M a yb) := by
  have hA : Measurable (M.A a) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A a) from (hsmooth a).1)).1.continuous.measurable
  haveI := (lemma_5_mu M L hnorm hsmooth a yb hp).1
  haveI : ∀ θ, IsProbabilityMeasure (rewSeq M a θ) := rewSeq_isProb M hnorm a
  constructor
  rw [armLaw_apply M hnorm a hA yb _ MeasurableSet.univ]
  simp

/-- Almost-sure closed form of the posterior predictive mean after `n` observations. -/
theorem ae_muBar_post (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (n : ℕ) :
    ∀ᵐ ω ∂(armLaw M a yb), muBar M a (yb.1 + Ssum n ω.2, yb.2 + n) =
      (yb.1 + Ssum n ω.2) / (yb.2 + n) := by
  have hA : Measurable (M.A a) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A a) from (hsmooth a).1)).1.continuous.measurable
  have hS := measurable_Ssum n
  have hmeas : MeasurableSet {ω : ℝ × (ℕ → ℝ) | muBar M a (yb.1 + Ssum n ω.2, yb.2 + n) =
      (yb.1 + Ssum n ω.2) / (yb.2 + n)} := by
    have h1 : Measurable (fun ω : ℝ × (ℕ → ℝ) => muBar M a (yb.1 + Ssum n ω.2, yb.2 + n)) :=
      (measurable_muBar M L hnorm hsmooth a).comp (by fun_prop)
    have h2 : Measurable (fun ω : ℝ × (ℕ → ℝ) => (yb.1 + Ssum n ω.2) / (yb.2 + n)) := by fun_prop
    exact measurableSet_eq_fun h1 h2
  rw [ae_iff]
  change armLaw M a yb {ω : ℝ × (ℕ → ℝ) | muBar M a (yb.1 + Ssum n ω.2, yb.2 + n) =
      (yb.1 + Ssum n ω.2) / (yb.2 + n)}ᶜ = 0
  rw [armLaw_apply M hnorm a hA yb _ hmeas.compl]
  have h0 : ∀ θ, rewSeq M a θ (Prod.mk θ ⁻¹' {ω : ℝ × (ℕ → ℝ) |
      muBar M a (yb.1 + Ssum n ω.2, yb.2 + n) = (yb.1 + Ssum n ω.2) / (yb.2 + n)}ᶜ) = 0 := by
    intro θ
    have := ae_proper_Ssum M hnorm a hA yb hp θ n
    rw [ae_iff] at this
    refine measure_mono_null ?_ this
    intro r hr
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_setOf_eq] at hr ⊢
    intro hpr
    exact hr (lemma_5_mu M L hnorm hsmooth a _ hpr).2.2.1
  rw [lintegral_congr fun θ => h0 θ]; simp

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

/-- If every exponential moment of `X` exists and `𝔼 e^{tX} ≤ e^{tc + s t²/2}` for all `t`,
then `𝔼X = c` and `X - c` is sub-Gaussian with variance proxy `s`. -/
theorem subgaussian_of_mgf_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (c s : ℝ)
    (hint : ∀ t, Integrable (fun ω => Real.exp (t * X ω)) μ)
    (hle : ∀ t, ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp (t * c + s * t ^ 2 / 2)) :
    Integrable X μ ∧ ∫ ω, X ω ∂μ = c ∧
      HasSubgaussianMGF (fun ω => X ω - c) (Real.toNNReal s) μ := by
  have hint' : ∀ t, Integrable (fun ω => Real.exp (t * (X ω - c))) μ := by
    intro t
    have := (hint t).const_mul (Real.exp (-(t * c)))
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only; rw [← Real.exp_add]; ring_nf
  have hmgf : ∀ t, mgf (fun ω => X ω - c) μ t ≤ Real.exp ((Real.toNNReal s : ℝ) * t ^ 2 / 2) := by
    intro t
    have e : mgf (fun ω => X ω - c) μ t = Real.exp (-(t * c)) * ∫ ω, Real.exp (t * X ω) ∂μ := by
      unfold mgf; rw [← integral_const_mul]; congr 1; funext ω; rw [← Real.exp_add]; ring_nf
    rw [e]
    calc Real.exp (-(t * c)) * ∫ ω, Real.exp (t * X ω) ∂μ
        ≤ Real.exp (-(t * c)) * Real.exp (t * c + s * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hle t) (Real.exp_pos _).le
      _ = Real.exp (s * t ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((Real.toNNReal s : ℝ) * t ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          have := Real.le_coe_toNNReal s
          have ht : 0 ≤ t ^ 2 := sq_nonneg t
          nlinarith
  have hsub : HasSubgaussianMGF (fun ω => X ω - c) (Real.toNNReal s) μ := ⟨hint', hmgf⟩
  have hXint : Integrable X μ := by
    refine Integrable.mono' ((hint 1).add (hint (-1))) (Real.aemeasurable_of_aemeasurable_exp
      ((hint 1).1.aemeasurable.congr (Filter.Eventually.of_forall fun ω => by simp))).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun r => ?_
    simp only [one_mul, neg_mul, Real.norm_eq_abs, Pi.add_apply]
    rcases abs_cases (X r) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; linarith [Real.add_one_le_exp (X r), Real.exp_pos (-X r)]
    · rw [h]; linarith [Real.add_one_le_exp (-X r), Real.exp_pos (X r)]
  refine ⟨hXint, ?_, hsub⟩
  -- the mean: derivative of `exp(s t²/2) - mgf` at its minimum 0
  have hset : integrableExpSet (fun ω => X ω - c) μ = Set.univ := by
    ext t; simp only [integrableExpSet, Set.mem_univ, iff_true]; exact hint' t
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω => X ω - c) μ) := by
    rw [hset, interior_univ]; trivial
  set s' : ℝ := (Real.toNNReal s : ℝ)
  let h : ℝ → ℝ := fun t => Real.exp (s' * t ^ 2 / 2) - mgf (fun ω => X ω - c) μ t
  have hmin : IsLocalMin h 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [h, mgf_zero, probReal_univ]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.exp_zero, sub_self]
    linarith [hmgf t]
  have hd1 : HasDerivAt (fun t : ℝ => Real.exp (s' * t ^ 2 / 2)) 0 0 := by
    have := (((hasDerivAt_pow 2 (0:ℝ)).const_mul s').div_const 2).exp
    simpa using this
  have hd2 := hasDerivAt_mgf h0
  have hd := hd1.sub hd2
  have := hmin.hasDerivAt_eq_zero hd
  simp only [zero_mul, Real.exp_zero, mul_one, zero_sub, neg_eq_zero] at this
  rw [integral_sub hXint (integrable_const c)] at this
  simp at this
  linarith

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem int_le_of_lint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ)
    (hf : AEStronglyMeasurable f μ) (h0 : ∀ x, 0 ≤ f x) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ B := by
  refine ⟨⟨hf, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)]
    exact lt_of_le_of_lt hB ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hf]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hB

theorem A_shift_le (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (θ s : ℝ) : M.A a (θ + s) - M.A a θ ≤ s * mu M a θ + L * s ^ 2 / 2 := by
  have h := smooth_taylor_upper (M.A a) L (hsmooth a).1 (hsmooth a).2 θ (θ + s)
  have hd : DifferentiableAt ℝ (M.A a) θ :=
    ((hsmooth a).1.differentiable (by norm_num)).differentiableAt
  rw [mu_eq_deriv M hnorm a θ hd]
  have : θ + s - θ = s := by ring
  rw [this] at h
  nlinarith

theorem lint_armLaw_exp_le (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (a : Fin K) (yb : ℝ × ℝ) (n : ℕ) (β : ℝ) (g : ℝ → ℝ)
    (hg : Measurable g) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (g ω.1 + β * Ssum n ω.2)) ∂(armLaw M a yb) ≤
      ∫⁻ θ, ENNReal.ofReal (Real.exp (g θ + n * (β * mu M a θ + L * β ^ 2 / 2))) ∂(prior M a yb) := by
  have hA : Measurable (M.A a) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A a) from (hsmooth a).1)).1.continuous.measurable
  have hS := measurable_Ssum n
  rw [lintegral_armLaw M hnorm a hA yb _ (by fun_prop)]
  refine lintegral_mono fun θ => ?_
  have e : ∀ r : ℕ → ℝ, ENNReal.ofReal (Real.exp (g θ + β * Ssum n r)) =
      ENNReal.ofReal (Real.exp (g θ)) * ENNReal.ofReal (Real.exp (β * Ssum n r)) := by
    intro r; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [e]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_Ssum M hnorm a θ β n,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h := A_shift_le M L hnorm hsmooth a θ β
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem lint_prior_exp_mu_le (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (c γ : ℝ) :
    ∫⁻ θ, ENNReal.ofReal (Real.exp (c + γ * mu M a θ)) ∂(prior M a yb) ≤
      ENNReal.ofReal (Real.exp (c + γ * yb.1 / yb.2 + L * γ ^ 2 / (2 * yb.2))) := by
  obtain ⟨hi, hle⟩ := mu_exp_moment M L hnorm hsmooth a yb hp γ
  have e : ∀ θ, ENNReal.ofReal (Real.exp (c + γ * mu M a θ)) =
      ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (γ * mu M a θ)) := by
    intro θ; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [e]
  have hm := measurable_mu M L hnorm hsmooth a
  rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun θ => (Real.exp_pos _).le), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show c + γ * yb.1 / yb.2 + L * γ ^ 2 / (2 * yb.2) =
    c + (γ * yb.1 / yb.2 + L * γ ^ 2 / (2 * yb.2)) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- (D): mgf of the posterior predictive mean after `n` observations, under the outcome law. -/
theorem armLaw_mgf_hat (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (n : ℕ) (t : ℝ) :
    Integrable (fun ω : ℝ × (ℕ → ℝ) =>
        Real.exp (t * (muBar M a (yb.1 + Ssum n ω.2, yb.2 + n) - yb.1 / yb.2))) (armLaw M a yb) ∧
    ∫ ω, Real.exp (t * (muBar M a (yb.1 + Ssum n ω.2, yb.2 + n) - yb.1 / yb.2)) ∂(armLaw M a yb) ≤
      Real.exp (L * n / (yb.2 * (yb.2 + n)) * t ^ 2 / 2) := by
  have hν := hp.1
  have hνn : 0 < yb.2 + n := by positivity
  have hS := measurable_Ssum n
  have hmb := measurable_muBar M L hnorm hsmooth a
  refine int_le_of_lint _ _ (Measurable.aestronglyMeasurable (by fun_prop)) (fun _ => (Real.exp_pos _).le) _ (Real.exp_pos _).le ?_
  set β := t / (yb.2 + n) with hβ
  set α := -(t * n * yb.1 / (yb.2 * (yb.2 + n))) with hα
  have hae : (fun ω : ℝ × (ℕ → ℝ) => ENNReal.ofReal
      (Real.exp (t * (muBar M a (yb.1 + Ssum n ω.2, yb.2 + n) - yb.1 / yb.2)))) =ᵐ[armLaw M a yb]
      fun ω => ENNReal.ofReal (Real.exp ((fun _ : ℝ => α) ω.1 + β * Ssum n ω.2)) := by
    filter_upwards [ae_muBar_post M L hnorm hsmooth a yb hp n] with ω hω
    rw [hω]
    congr 2
    simp only [hα, hβ]
    field_simp
    ring
  rw [lintegral_congr_ae hae]
  refine (lint_armLaw_exp_le M L hnorm hsmooth a yb n β _ measurable_const).trans ?_
  have e : ∀ θ, α + n * (β * mu M a θ + L * β ^ 2 / 2) = (α + n * (L * β ^ 2 / 2)) + (n * β) * mu M a θ := by
    intro θ; ring
  simp_rw [e]
  refine (lint_prior_exp_mu_le M L hnorm hsmooth a yb hp _ _).trans (le_of_eq ?_)
  congr 2
  simp only [hα, hβ]
  field_simp
  ring

/-- (E): mgf of `μ_a(θ_a) − μ̂_{a,n}` under the outcome law. -/
theorem armLaw_mgf_gap (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (n : ℕ) (t : ℝ) :
    Integrable (fun ω : ℝ × (ℕ → ℝ) =>
        Real.exp (t * (mu M a ω.1 - muBar M a (yb.1 + Ssum n ω.2, yb.2 + n)))) (armLaw M a yb) ∧
    ∫ ω, Real.exp (t * (mu M a ω.1 - muBar M a (yb.1 + Ssum n ω.2, yb.2 + n))) ∂(armLaw M a yb) ≤
      Real.exp (L / (yb.2 + n) * t ^ 2 / 2) := by
  have hν := hp.1
  have hνn : 0 < yb.2 + n := by positivity
  have hS := measurable_Ssum n
  have hmb := measurable_muBar M L hnorm hsmooth a
  have hm := measurable_mu M L hnorm hsmooth a
  refine int_le_of_lint _ _ (Measurable.aestronglyMeasurable (by fun_prop)) (fun _ => (Real.exp_pos _).le) _ (Real.exp_pos _).le ?_
  set β := t / (yb.2 + n) with hβ
  have hae : (fun ω : ℝ × (ℕ → ℝ) => ENNReal.ofReal
      (Real.exp (t * (mu M a ω.1 - muBar M a (yb.1 + Ssum n ω.2, yb.2 + n))))) =ᵐ[armLaw M a yb]
      fun ω => ENNReal.ofReal (Real.exp ((fun θ => t * mu M a θ - t * yb.1 / (yb.2 + n)) ω.1 +
        (-β) * Ssum n ω.2)) := by
    filter_upwards [ae_muBar_post M L hnorm hsmooth a yb hp n] with ω hω
    rw [hω]
    congr 2
    simp only [hβ]
    field_simp
    ring
  rw [lintegral_congr_ae hae]
  refine (lint_armLaw_exp_le M L hnorm hsmooth a yb n (-β) _ ((hm.const_mul t).sub_const _)).trans ?_
  have e : ∀ θ, t * mu M a θ - t * yb.1 / (yb.2 + n) + n * (-β * mu M a θ + L * (-β) ^ 2 / 2) =
      (-(t * yb.1 / (yb.2 + n)) + n * (L * β ^ 2 / 2)) + (t - n * β) * mu M a θ := by
    intro θ; ring
  simp_rw [e]
  refine (lint_prior_exp_mu_le M L hnorm hsmooth a yb hp _ _).trans (le_of_eq ?_)
  congr 2
  simp only [hβ]
  field_simp
  ring

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem I_isProb (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) : IsProbabilityMeasure (I M y) := by
  haveI := fun b => armLaw_isProb M L hnorm hsmooth b (y b) (hall b)
  unfold I; infer_instance

theorem I_map_eval (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) :
    (I M y).map (fun ω => ω a) = armLaw M a (y a) := by
  haveI := fun b => armLaw_isProb M L hnorm hsmooth b (y b) (hall b)
  exact (measurePreserving_eval_infinitePi (fun b => armLaw M b (y b)) a).map_eq

theorem integral_I_eval (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K)
    (F : ℝ × (ℕ → ℝ) → ℝ) (hF : Measurable F) :
    ∫ ω, F (ω a) ∂(I M y) = ∫ x, F x ∂(armLaw M a (y a)) := by
  rw [← I_map_eval M L hnorm hsmooth y hall a,
    integral_map (measurable_pi_apply a).aemeasurable hF.aestronglyMeasurable]

theorem integrable_I_eval (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K)
    (F : ℝ × (ℕ → ℝ) → ℝ) (hF : Integrable F (armLaw M a (y a))) :
    Integrable (fun ω => F (ω a)) (I M y) := by
  rw [← I_map_eval M L hnorm hsmooth y hall a] at hF
  exact hF.comp_measurable (measurable_pi_apply a)

/-- Lemma 5 (3) at an arbitrary proper belief: `μ̂_{a,n} − μ̄_a` is sub-Gaussian under `ℐ(y)`. -/
theorem hat_subG_I (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) (n : ℕ) :
    Integrable (fun ω => muHat M y a n ω) (I M y) ∧
    ∫ ω, muHat M y a n ω ∂(I M y) = muBar M a (y a) ∧
    HasSubgaussianMGF (fun ω => muHat M y a n ω - muBar M a (y a))
      (Real.toNNReal (L * n / ((y a).2 * ((y a).2 + n)))) (I M y) := by
  haveI := I_isProb M L hnorm hsmooth y hall
  have hmu := (lemma_5_mu M L hnorm hsmooth a (y a) (hall a)).2.2.1
  have hS := measurable_Ssum n
  have hmb := measurable_muBar M L hnorm hsmooth a
  set F : ℝ × (ℕ → ℝ) → ℝ := fun x => muBar M a ((y a).1 + Ssum n x.2, (y a).2 + n) with hF
  have hFm : Measurable F := hmb.comp (by fun_prop)
  have hX : (fun ω => muHat M y a n ω) = fun ω => F (ω a) := rfl
  rw [hX]
  apply subgaussian_of_mgf_bound
  · intro t
    have h := (armLaw_mgf_hat M L hnorm hsmooth a (y a) (hall a) n t).1
    have h2 : Integrable (fun x => Real.exp (t * (F x - (y a).1 / (y a).2)) * Real.exp (t * ((y a).1 / (y a).2)))
        (armLaw M a (y a)) := h.mul_const _
    have e : (fun x => Real.exp (t * (F x - (y a).1 / (y a).2)) * Real.exp (t * ((y a).1 / (y a).2))) =
        fun x => Real.exp (t * F x) := by
      funext x; rw [← Real.exp_add]; ring_nf
    rw [e] at h2
    exact integrable_I_eval M L hnorm hsmooth y hall a _ h2
  · intro t
    rw [integral_I_eval M L hnorm hsmooth y hall a (fun x => Real.exp (t * F x)) (by fun_prop)]
    have h := (armLaw_mgf_hat M L hnorm hsmooth a (y a) (hall a) n t).2
    have e : (fun x => Real.exp (t * F x)) =
        fun x => Real.exp (t * (F x - (y a).1 / (y a).2)) * Real.exp (t * ((y a).1 / (y a).2)) := by
      funext x; rw [← Real.exp_add]; ring_nf
    rw [e, integral_mul_const, hmu]
    calc (∫ x, Real.exp (t * (F x - (y a).1 / (y a).2)) ∂(armLaw M a (y a))) *
          Real.exp (t * ((y a).1 / (y a).2))
        ≤ Real.exp (L * n / ((y a).2 * ((y a).2 + n)) * t ^ 2 / 2) *
          Real.exp (t * ((y a).1 / (y a).2)) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

/-- mgf of `μ_a(θ_a) − μ̂_{a,n}` under `ℐ(y)`. -/
theorem gap_mgf_I (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) (n : ℕ) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * (mu M a (ω a).1 - muHat M y a n ω))) (I M y) ∧
    ∫ ω, Real.exp (t * (mu M a (ω a).1 - muHat M y a n ω)) ∂(I M y) ≤
      Real.exp (L / ((y a).2 + n) * t ^ 2 / 2) := by
  have hS := measurable_Ssum n
  have hmb := measurable_muBar M L hnorm hsmooth a
  have hm := measurable_mu M L hnorm hsmooth a
  obtain ⟨h1, h2⟩ := armLaw_mgf_gap M L hnorm hsmooth a (y a) (hall a) n t
  refine ⟨integrable_I_eval M L hnorm hsmooth y hall a _ h1, ?_⟩
  have := integral_I_eval M L hnorm hsmooth y hall a
    (fun x => Real.exp (t * (mu M a x.1 - muBar M a ((y a).1 + Ssum n x.2, (y a).2 + n))))
    (by fun_prop)
  exact this ▸ h2

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

/-- Prepend a reward `p.1` to a reward sequence `p.2`. -/
def consR (p : ℝ × (ℕ → ℝ)) : ℕ → ℝ := fun i =>
  match i with
  | 0 => p.1
  | j + 1 => p.2 j

@[simp] theorem consR_zero (p : ℝ × (ℕ → ℝ)) : consR p 0 = p.1 := rfl
@[simp] theorem consR_succ (p : ℝ × (ℕ → ℝ)) (j : ℕ) : consR p (j + 1) = p.2 j := rfl

theorem measurable_consR : Measurable consR := by
  refine measurable_pi_lambda _ fun i => ?_
  cases i with
  | zero => exact measurable_fst
  | succ j => exact (measurable_pi_apply j).comp measurable_snd

theorem Ssum_consR (r : ℝ) (s : ℕ → ℝ) (n : ℕ) : Ssum (n + 1) (consR (r, s)) = r + Ssum n s := by
  unfold Ssum
  rw [Finset.sum_range_succ']
  simp only [consR_succ, consR_zero]
  ring

theorem prod_split_zero (s : Finset ℕ) (g : ℕ → ENNReal) :
    ∏ i ∈ s, g i = (if 0 ∈ s then g 0 else 1) *
      ∏ j ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), g (j + 1) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun x => x ∈ Set.range Nat.succ)]
  rw [show (∏ j ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), g (j + 1)) =
      ∏ x ∈ s with x ∈ Set.range Nat.succ, g x from Finset.prod_preimage' _ _ _ _]
  rw [mul_comm]
  congr 1
  have : s.filter (fun x => x ∉ Set.range Nat.succ) = s.filter (fun x => x = 0) := by
    refine Finset.filter_congr fun x _ => ?_
    constructor
    · intro h; by_contra h0
      exact h ⟨x - 1, by omega⟩
    · rintro rfl ⟨y, hy⟩; omega
  rw [this, Finset.filter_eq']
  split_ifs <;> simp

theorem rewSeq_map_cons (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K) (θ : ℝ) :
    ((rewardLaw M a θ).prod (rewSeq M a θ)).map consR = rewSeq M a θ := by
  have := rewardLaw_isProb M hnorm a θ
  have := rewSeq_isProb M hnorm a θ
  conv_rhs => rw [show rewSeq M a θ = Measure.infinitePi fun _ : ℕ => rewardLaw M a θ from rfl]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_consR (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  classical
  have hpre : consR ⁻¹' Set.pi (↑s) t = (if 0 ∈ s then t 0 else Set.univ) ×ˢ
      Set.pi (↑(s.preimage Nat.succ (Nat.succ_injective.injOn))) (fun j => t (j + 1)) := by
    ext ⟨x, r⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun j hj => h (j + 1) hj⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => rw [if_pos hi] at h0; exact h0
      | succ j => exact h1 j hi
  rw [hpre, Measure.prod_prod, show rewSeq M a θ = Measure.infinitePi fun _ : ℕ => rewardLaw M a θ
    from rfl, Measure.infinitePi_pi (μ := fun _ : ℕ => rewardLaw M a θ)
      (s := s.preimage Nat.succ (Nat.succ_injective.injOn)) (t := fun j => t (j + 1))
      (fun i _ => ht _), prod_split_zero s (fun i => rewardLaw M a θ (t i))]
  congr 1
  split_ifs <;> simp

theorem lintegral_rewSeq_cons (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K) (θ : ℝ)
    (g : (ℕ → ℝ) → ENNReal) (hg : Measurable g) :
    ∫⁻ r, g r ∂(rewSeq M a θ) =
      ∫⁻ x, ∫⁻ r, g (consR (x, r)) ∂(rewSeq M a θ) ∂(rewardLaw M a θ) := by
  have := rewardLaw_isProb M hnorm a θ
  have := rewSeq_isProb M hnorm a θ
  conv_lhs => rw [← rewSeq_map_cons M hnorm a θ]
  rw [lintegral_map hg measurable_consR]
  exact lintegral_prod (fun z => g (consR z)) (hg.comp measurable_consR).aemeasurable

/-- Joint one-step Bayes mixture: `θ ∼ prior(yb), r ∼ R(θ)` equals `r ∼ pred(yb), θ ∼ prior(U yb r)`. -/
theorem joint_mixture (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb)
    (F : ℝ × ℝ → ENNReal) (hF : Measurable F) :
    ∫⁻ r, (∫⁻ θ, F (θ, r) ∂(prior M a (U yb r))) ∂(predLaw M a yb) =
      ∫⁻ θ, ∫⁻ r, F (θ, r) ∂(rewardLaw M a θ) ∂(prior M a yb) := by
  have := h_isFinite M hnorm a
  have hZ := priorMass_pos M a yb hp
  have hU : Measurable (U yb) := by unfold U; fun_prop
  have hΦ : Measurable (fun r => ∫⁻ θ, F (θ, r) ∂(prior M a (U yb r))) :=
    Measurable.lintegral_kernel_prod_right' (κ := (priorK M a hA).comap (U yb) hU)
      (f := fun p : ℝ × ℝ => F (p.2, p.1)) (hF.comp measurable_swap)
  rw [lintegral_predLaw M hnorm a hA yb _ hΦ]
  have key : ∀ᵐ r ∂(M.h a), predDens M a yb r * ∫⁻ θ, F (θ, r) ∂(prior M a (U yb r)) =
      ∫⁻ θ, ENNReal.ofReal (Real.exp (yb.1 * θ - yb.2 * M.A a θ) / priorMass M a yb) *
        (ENNReal.ofReal (Real.exp (θ * r - M.A a θ)) * F (θ, r)) := by
    filter_upwards [predDens_lt_top_ae M hnorm a hA yb hp] with r hr
    have hpr := proper_of_predDens_lt_top M a hA yb hp r hr
    have hZr := priorMass_pos M a (U yb r) hpr
    have hq : predDens M a yb r = ENNReal.ofReal (priorMass M a (U yb r) / priorMass M a yb) := by
      unfold predDens
      rw [← ofReal_integral_eq_lintegral_ofReal (hpr.2.div_const _)
        (Filter.Eventually.of_forall fun θ => div_nonneg (Real.exp_pos _).le hZ.le), integral_div]
      rfl
    rw [hq]
    unfold prior
    rw [lintegral_withDensity_eq_lintegral_mul _ (by
        simp only [U]; have := measurable_priorMass M a hA; fun_prop) (by fun_prop),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext θ
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hZr.le hZ.le),
      ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ.le)]
    congr 2
    rw [conj_identity]; field_simp
  rw [lintegral_congr_ae key, lintegral_lintegral_swap (by
    have := measurable_priorMass M a hA
    apply Measurable.aemeasurable
    fun_prop)]
  have hRm : Measurable (fun θ => ∫⁻ r, F (θ, r) ∂(rewardLaw M a θ)) :=
    Measurable.lintegral_kernel_prod_right' (κ := rewardK M hnorm a hA) hF
  unfold prior
  rw [lintegral_withDensity_eq_lintegral_mul _ (by
      have := measurable_priorMass M a hA; fun_prop) hRm]
  congr 1; funext θ
  simp only [Pi.mul_apply]
  unfold rewardLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

/-- `rewSeq` as a Markov kernel. -/
noncomputable def rewSeqK (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) : Kernel ℝ (ℕ → ℝ) :=
  ⟨fun θ => rewSeq M a θ, measurable_rewSeq M hnorm a hA⟩

instance (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K) (hA : Measurable (M.A a)) :
    IsMarkovKernel (rewSeqK M hnorm a hA) :=
  ⟨fun θ => rewSeq_isProb M hnorm a θ⟩

/-- One-step shift identity for the single-arm outcome law. -/
theorem armLaw_shift (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb)
    (f : ℝ × (ℕ → ℝ) → ENNReal) (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(armLaw M a yb) =
      ∫⁻ r, ∫⁻ ω, f (ω.1, consR (r, ω.2)) ∂(armLaw M a (U yb r)) ∂(predLaw M a yb) := by
  rw [lintegral_armLaw M hnorm a hA yb f hf]
  have hg : ∀ θ, ∫⁻ s, f (θ, s) ∂(rewSeq M a θ) =
      ∫⁻ x, ∫⁻ s, f (θ, consR (x, s)) ∂(rewSeq M a θ) ∂(rewardLaw M a θ) := fun θ =>
    lintegral_rewSeq_cons M hnorm a θ _ (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [hg]
  have hF : Measurable (fun p : ℝ × ℝ => ∫⁻ s, f (p.1, consR (p.2, s)) ∂(rewSeq M a p.1)) :=
    Measurable.lintegral_kernel_prod_right' (κ := (rewSeqK M hnorm a hA).comap Prod.fst measurable_fst)
      (f := fun q : (ℝ × ℝ) × (ℕ → ℝ) => f (q.1.1, consR (q.1.2, q.2)))
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_consR.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  rw [← joint_mixture M hnorm a hA yb hp _ hF]
  congr 1; funext r
  exact (lintegral_armLaw M hnorm a hA (U yb r) (fun ω => f (ω.1, consR (r, ω.2)))
    (hf.comp (measurable_fst.prodMk
      (measurable_consR.comp (measurable_const.prodMk measurable_snd))))).symm

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem aux_gauss_tail6 (σ z : ℝ) (hσ : 0 < σ) (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => Real.exp (-(z * σ + t) ^ 2 / (2 * σ ^ 2))) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0:ℝ), Real.exp (-(z * σ + t) ^ 2 / (2 * σ ^ 2)) ≤ σ / z * Real.exp (-z ^ 2 / 2) := by
  set G : ℝ → ℝ := fun t => -(σ / z) * Real.exp (-(z * σ + t) ^ 2 / (2 * σ ^ 2)) with hG
  set g : ℝ → ℝ := fun t => (z * σ + t) / (z * σ) * Real.exp (-(z * σ + t) ^ 2 / (2 * σ ^ 2)) with hg
  have hder : ∀ t ∈ Set.Ici (0:ℝ), HasDerivAt G (g t) t := by
    intro t _
    have hp : HasDerivAt (fun t : ℝ => (z * σ + t) ^ 2) (2 * (z * σ + t)) t := by
      have h := (hasDerivAt_id t).const_add (z * σ)
      have := (hasDerivAt_pow 2 (z * σ + t)).comp t h
      refine this.congr_deriv ?_
      simp
    have h1 : HasDerivAt (fun t : ℝ => -(z * σ + t) ^ 2 / (2 * σ ^ 2))
        (-(2 * (z * σ + t)) / (2 * σ ^ 2)) t := (hp.neg).div_const (2 * σ ^ 2)
    have h2 := (h1.exp).const_mul (-(σ / z))
    refine h2.congr_deriv ?_
    simp only [hg]
    field_simp
  have hgnn : ∀ t ∈ Set.Ioi (0:ℝ), 0 ≤ g t := by
    intro t ht
    have : 0 < t := ht
    simp only [hg]
    positivity
  have hlim : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ => z * σ + t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id
    have h1 : Filter.Tendsto (fun t : ℝ => (z * σ + t) ^ 2 / (2 * σ ^ 2)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by positivity) ((Filter.tendsto_pow_atTop (by norm_num)).comp h0)
    have h2 : Filter.Tendsto (fun t : ℝ => -((z * σ + t) ^ 2 / (2 * σ ^ 2))) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp h1
    have h3 := Real.tendsto_exp_atBot.comp h2
    have h4 := h3.const_mul (-(σ / z))
    simpa [hG, neg_div, Function.comp_def] using h4
  have hint : IntegrableOn g (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hder hgnn hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hder hint hlim
  have hdom : ∀ t ∈ Set.Ioi (0:ℝ), Real.exp (-(z * σ + t) ^ 2 / (2 * σ ^ 2)) ≤ g t := by
    intro t ht
    have ht' : 0 < t := ht
    simp only [hg]
    have hc : 1 ≤ (z * σ + t) / (z * σ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith [Real.exp_pos (-(z * σ + t) ^ 2 / (2 * σ ^ 2))]
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (-(z * σ + t) ^ 2 / (2 * σ ^ 2)))
      (volume.restrict (Set.Ioi 0)) := by
    apply Continuous.aestronglyMeasurable
    fun_prop
  have hI : IntegrableOn (fun t : ℝ => Real.exp (-(z * σ + t) ^ 2 / (2 * σ ^ 2))) (Set.Ioi 0) := by
    refine Integrable.mono' hint hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hdom t ht
  refine ⟨hI, ?_⟩
  calc ∫ t in Set.Ioi (0:ℝ), Real.exp (-(z * σ + t) ^ 2 / (2 * σ ^ 2))
      ≤ ∫ t in Set.Ioi (0:ℝ), g t := setIntegral_mono_on hI hint measurableSet_Ioi hdom
    _ = σ / z * Real.exp (-z ^ 2 / 2) := by
      rw [hval]
      simp only [hG]
      have : -(z * σ + 0) ^ 2 / (2 * σ ^ 2) = -z ^ 2 / 2 := by
        field_simp
        ring
      rw [this]; ring

/-- Tail-integration with an arbitrary center `m` (Lemma 4 without the mean). -/
theorem tail_center {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Integrable X μ) (m σ : ℝ) (hσ : 0 < σ)
    (htail : ∀ z : ℝ, 0 ≤ z → (μ {ω | m + z * σ ≤ X ω}).toReal ≤ Real.exp (-z ^ 2 / 2)) :
    ∀ z : ℝ, 0 < z → ∫ ω, max (X ω - (m + z * σ)) 0 ∂μ ≤ σ / z * Real.exp (-z ^ 2 / 2) := by
  intro z hz
  obtain ⟨hI, hv⟩ := aux_gauss_tail6 σ z hσ hz
  have hfint : Integrable (fun ω => max (X ω - (m + z * σ)) 0) μ :=
    (hX.sub (integrable_const (m + z * σ))).pos_part
  have hfnn : 0 ≤ᵐ[μ] (fun ω => max (X ω - (m + z * σ)) 0) :=
    Filter.Eventually.of_forall (fun ω => le_max_right _ _)
  rw [hfint.integral_eq_integral_meas_lt hfnn]
  refine le_trans ?_ hv
  refine integral_mono_of_nonneg ?_ hI ?_
  · exact Filter.Eventually.of_forall (fun t => ENNReal.toReal_nonneg)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun t ht => ?_))
    have ht' : 0 < t := ht
    have hsub : {a | t < max (X a - (m + z * σ)) 0} ⊆ {ω | m + (z + t / σ) * σ ≤ X ω} := by
      intro a ha
      simp only [Set.mem_setOf_eq] at ha ⊢
      have h1 : t < X a - (m + z * σ) := by
        rcases lt_max_iff.1 ha with h | h
        · exact h
        · linarith
      have : (z + t / σ) * σ = z * σ + t := by field_simp
      rw [this]; linarith
    calc μ.real {a | t < max (X a - (m + z * σ)) 0}
        ≤ μ.real {ω | m + (z + t / σ) * σ ≤ X ω} := measureReal_mono hsub
      _ ≤ Real.exp (-(z + t / σ) ^ 2 / 2) := htail _ (by positivity)
      _ = Real.exp (-(z * σ + t) ^ 2 / (2 * σ ^ 2)) := by
        congr 1; field_simp

/-- Running maximum `max_{0 ≤ i ≤ n} f i`, defined recursively by peeling off `f 0`. -/
def runMax (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => max (f 0) (runMax (fun i => f (i + 1)) n)

theorem runMax_eq_sup' (n : ℕ) : ∀ f : ℕ → ℝ,
    runMax f n = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one f := by
  induction n with
  | zero => intro f; simp [runMax]
  | succ n ih =>
    intro f
    rw [runMax, ih]
    apply le_antisymm
    · refine max_le (Finset.le_sup' f (by simp)) (Finset.sup'_le _ _ fun i hi => ?_)
      exact Finset.le_sup' f (by simp at hi ⊢; omega)
    · refine Finset.sup'_le _ _ fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; exact le_max_left _ _
      · have : f i = f ((i - 1) + 1) := by congr 1; omega
        rw [this]
        exact le_max_of_le_right (Finset.le_sup' (fun j => f (j + 1)) (by simp at hi ⊢; omega))

theorem measurable_runMax {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) :
    ∀ F : ℕ → Ω → ℝ, (∀ i, Measurable (F i)) → Measurable (fun ω => runMax (fun i => F i ω) n) := by
  induction n with
  | zero => intro F hF; exact hF 0
  | succ n ih =>
    intro F hF
    exact (hF 0).max (ih (fun i => F (i + 1)) fun i => hF (i + 1))

theorem abs_runMax_le (n : ℕ) : ∀ f : ℕ → ℝ, |runMax f n| ≤ ∑ i ∈ Finset.range (n + 1), |f i| := by
  induction n with
  | zero => intro f; simp [runMax]
  | succ n ih =>
    intro f
    rw [runMax, Finset.sum_range_succ']
    have h1 := ih (fun i => f (i + 1))
    have h2 : |max (f 0) (runMax (fun i => f (i + 1)) n)| ≤ |f 0| + |runMax (fun i => f (i + 1)) n| := by
      rcases le_total (f 0) (runMax (fun i => f (i + 1)) n) with h | h
      · rw [max_eq_right h]; linarith [abs_nonneg (f 0)]
      · rw [max_eq_left h]; linarith [abs_nonneg (runMax (fun i => f (i + 1)) n)]
    linarith

theorem integrable_runMax {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ)
    (F : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (F i)) (hi : ∀ i, Integrable (F i) μ) :
    Integrable (fun ω => runMax (fun i => F i ω) n) μ := by
  refine Integrable.mono' (g := fun ω => ∑ i ∈ Finset.range (n + 1), |F i ω|)
    (integrable_finset_sum _ fun i _ => (hi i).abs)
    (measurable_runMax n F hm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_runMax_le n (fun i => F i ω)

/-- Posterior mean after `i` rewards, for a single arm. -/
noncomputable def mh1 (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) (i : ℕ) (ω : ℝ × (ℕ → ℝ)) : ℝ :=
  muBar M a (yb.1 + Ssum i ω.2, yb.2 + i)

theorem mh1_zero (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) (ω : ℝ × (ℕ → ℝ)) :
    mh1 M a yb 0 ω = muBar M a yb := by
  simp [mh1, Ssum]

theorem mh1_succ_cons (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) (i : ℕ) (θ r : ℝ) (s : ℕ → ℝ) :
    mh1 M a yb (i + 1) (θ, consR (r, s)) = mh1 M a (U yb r) i (θ, s) := by
  unfold mh1 U
  rw [Ssum_consR]
  congr 1
  ext
  · simp only; ring
  · simp only; push_cast; ring

theorem measurable_mh1 (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (i : ℕ) : Measurable (mh1 M a yb i) := by
  unfold mh1
  exact (measurable_muBar M L hnorm hsmooth a).comp
    ((measurable_const.add ((measurable_Ssum i).comp measurable_snd)).prodMk measurable_const)

theorem muBar_eq_div (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) : muBar M a yb = yb.1 / yb.2 := by
  have := armLaw_isProb M L hnorm hsmooth a yb hp
  obtain ⟨ω, hω⟩ := (ae_muBar_post M L hnorm hsmooth a yb hp 0).exists
  simpa [Ssum] using hω

/-- `μ̂_n` on the single-arm law: integrable, mean `μ̄`, and the mgf bound. -/
theorem mh1_props (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (n : ℕ) :
    Integrable (mh1 M a yb n) (armLaw M a yb) ∧
    ∫ ω, mh1 M a yb n ω ∂(armLaw M a yb) = muBar M a yb ∧
    (∀ t, Integrable (fun ω => Real.exp (t * mh1 M a yb n ω)) (armLaw M a yb)) ∧
    (∀ t, ∫ ω, Real.exp (t * mh1 M a yb n ω) ∂(armLaw M a yb) ≤
      Real.exp (t * muBar M a yb + L * n / (yb.2 * (yb.2 + n)) * t ^ 2 / 2)) ∧
    HasSubgaussianMGF (fun ω => mh1 M a yb n ω - muBar M a yb)
      (Real.toNNReal (L * n / (yb.2 * (yb.2 + n)))) (armLaw M a yb) := by
  have := armLaw_isProb M L hnorm hsmooth a yb hp
  rw [muBar_eq_div M L hnorm hsmooth a yb hp]
  have hint : ∀ t, Integrable (fun ω => Real.exp (t * mh1 M a yb n ω)) (armLaw M a yb) := by
    intro t
    have h := (armLaw_mgf_hat M L hnorm hsmooth a yb hp n t).1
    have h2 := h.const_mul (Real.exp (t * (yb.1 / yb.2)))
    refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [mh1]
    rw [← Real.exp_add]; congr 1; ring
  have hle : ∀ t, ∫ ω, Real.exp (t * mh1 M a yb n ω) ∂(armLaw M a yb) ≤
      Real.exp (t * (yb.1 / yb.2) + L * n / (yb.2 * (yb.2 + n)) * t ^ 2 / 2) := by
    intro t
    have h := (armLaw_mgf_hat M L hnorm hsmooth a yb hp n t).2
    have e : ∀ ω : ℝ × (ℕ → ℝ), Real.exp (t * mh1 M a yb n ω) = Real.exp (t * (yb.1 / yb.2)) *
        Real.exp (t * (muBar M a (yb.1 + Ssum n ω.2, yb.2 + n) - yb.1 / yb.2)) := by
      intro ω; simp only [mh1]; rw [← Real.exp_add]; congr 1; ring
    simp_rw [e]
    rw [integral_const_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  obtain ⟨h1, h2, h3⟩ := subgaussian_of_mgf_bound (armLaw M a yb) (mh1 M a yb n) (yb.1 / yb.2)
    (L * n / (yb.2 * (yb.2 + n))) hint (fun t => by
      have := hle t; rwa [show t * (yb.1 / yb.2) + L * n / (yb.2 * (yb.2 + n)) * t ^ 2 / 2 =
        t * (yb.1 / yb.2) + L * n / (yb.2 * (yb.2 + n)) * t ^ 2 / 2 from rfl] at this)
  exact ⟨h1, h2, hint, hle, h3⟩

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

/-- Jensen for the exponential, in `lintegral` form. -/
theorem ofReal_integral_le_lint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℝ)
    (hg : Integrable g μ) : ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  have h1 : ∫ x, g x ∂μ ≤ ∫ x, max (g x) 0 ∂μ :=
    integral_mono hg hg.pos_part (fun x => le_max_left _ _)
  have h2 : ∫ x, max (g x) 0 ∂μ = (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => max (g x) 0)
      (Filter.Eventually.of_forall fun x => le_max_right _ _)
      (hg.pos_part.aestronglyMeasurable)]
    congr 1
    refine lintegral_congr fun x => ?_
    rcases le_total (g x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  calc ENNReal.ofReal (∫ x, g x ∂μ) ≤ ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal) :=
        ENNReal.ofReal_le_ofReal (h1.trans h2.le)
    _ ≤ _ := ENNReal.ofReal_toReal_le

/-- Jensen for the exponential, in `lintegral` form. -/
theorem lint_exp_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Integrable X μ) (l : ℝ) :
    ENNReal.ofReal (Real.exp (l * ∫ x, X x ∂μ)) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (l * X x)) ∂μ := by
  set m := ∫ x, X x ∂μ with hm
  have hi2 : Integrable (fun x => l * (X x - m)) μ := (hX.sub (integrable_const m)).const_mul l
  have hg : Integrable (fun x => Real.exp (l * m) * (1 + l * (X x - m))) μ :=
    ((integrable_const 1).add hi2).const_mul _
  have hz : ∫ x, (X x - m) ∂μ = 0 := by
    rw [integral_sub hX (integrable_const m)]; simp [← hm]
  have hint : ∫ x, Real.exp (l * m) * (1 + l * (X x - m)) ∂μ = Real.exp (l * m) := by
    rw [integral_const_mul, integral_add (integrable_const 1) hi2, integral_const_mul, hz]
    simp
  calc ENNReal.ofReal (Real.exp (l * m))
      = ENNReal.ofReal (∫ x, Real.exp (l * m) * (1 + l * (X x - m)) ∂μ) := by rw [hint]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (l * m) * (1 + l * (X x - m))) ∂μ :=
        ofReal_integral_le_lint μ _ hg
    _ ≤ _ := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
        have h1 := Real.add_one_le_exp (l * (X x - m))
        have e : Real.exp (l * X x) = Real.exp (l * m) * Real.exp (l * (X x - m)) := by
          rw [← Real.exp_add]; ring_nf
        rw [e]
        have := Real.exp_pos (l * m)
        nlinarith)

theorem runMax_shift (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) (r : ℝ) (n : ℕ)
    (ω : ℝ × (ℕ → ℝ)) :
    runMax (fun i => mh1 M a yb i (ω.1, consR (r, ω.2))) (n + 1) =
      max (muBar M a yb) (runMax (fun i => mh1 M a (U yb r) i ω) n) := by
  rw [runMax, mh1_zero]
  congr 2
  funext i
  exact mh1_succ_cons M a yb i ω.1 r ω.2

/-- Doob's maximal inequality for `exp(l μ̂_i)`, by induction on the horizon. -/
theorem doob_arm (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (l : ℝ) (hl : 0 ≤ l) (c : ℝ) (n : ℕ) :
    ∀ yb, IsProperPrior M a yb →
      ENNReal.ofReal (Real.exp (l * c)) *
        ∫⁻ ω, (if c ≤ runMax (fun i => mh1 M a yb i ω) n then (1 : ENNReal) else 0)
          ∂(armLaw M a yb) ≤
      ∫⁻ ω, (if c ≤ runMax (fun i => mh1 M a yb i ω) n then
        ENNReal.ofReal (Real.exp (l * mh1 M a yb n ω)) else 0) ∂(armLaw M a yb) := by
  have hA : Measurable (M.A a) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A a) from (hsmooth a).1)).1.continuous.measurable
  have hR : ∀ yb' m, Measurable (fun ω => runMax (fun i => mh1 M a yb' i ω) m) := fun yb' m =>
    measurable_runMax m _ fun i => measurable_mh1 M L hnorm hsmooth a yb' i
  have hE : ∀ yb' m, Measurable (fun ω => ENNReal.ofReal (Real.exp (l * mh1 M a yb' m ω))) :=
    fun yb' m => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_mh1 M L hnorm hsmooth a yb' m)))
  induction n with
  | zero =>
    intro yb hp
    have := armLaw_isProb M L hnorm hsmooth a yb hp
    simp only [runMax, mh1_zero]
    by_cases hc : c ≤ muBar M a yb
    · simp only [if_pos hc, lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hl))
    · simp [if_neg hc]
  | succ n ih =>
    intro yb hp
    have := armLaw_isProb M L hnorm hsmooth a yb hp
    by_cases hc : c ≤ muBar M a yb
    · have hall : ∀ ω, c ≤ runMax (fun i => mh1 M a yb i ω) (n + 1) := fun ω => by
        rw [runMax, mh1_zero]; exact le_max_of_le_left hc
      simp only [hall, if_true, lintegral_const, measure_univ, mul_one]
      obtain ⟨hi, hm, -⟩ := mh1_props M L hnorm hsmooth a yb hp (n + 1)
      refine le_trans ?_ (lint_exp_ge _ _ hi l)
      rw [hm]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hl))
    · push Not at hc
      have hiff : ∀ r ω, (c ≤ runMax (fun i => mh1 M a yb i (ω.1, consR (r, ω.2))) (n + 1)) ↔
          c ≤ runMax (fun i => mh1 M a (U yb r) i ω) n := by
        intro r ω
        rw [runMax_shift, le_max_iff]
        constructor
        · rintro (h | h)
          · exact absurd h (not_le.mpr hc)
          · exact h
        · exact Or.inr
      have hPm : Measurable (fun ω => if c ≤ runMax (fun i => mh1 M a yb i ω) (n + 1) then
          (1 : ENNReal) else 0) :=
        Measurable.ite (measurableSet_le measurable_const (hR yb (n + 1))) measurable_const
          measurable_const
      have hQm : Measurable (fun ω => if c ≤ runMax (fun i => mh1 M a yb i ω) (n + 1) then
          ENNReal.ofReal (Real.exp (l * mh1 M a yb (n + 1) ω)) else 0) :=
        Measurable.ite (measurableSet_le measurable_const (hR yb (n + 1))) (hE yb (n + 1))
          measurable_const
      calc ENNReal.ofReal (Real.exp (l * c)) *
            ∫⁻ ω, (if c ≤ runMax (fun i => mh1 M a yb i ω) (n + 1) then (1 : ENNReal) else 0)
              ∂(armLaw M a yb)
          = ENNReal.ofReal (Real.exp (l * c)) * ∫⁻ r, ∫⁻ ω,
              (if c ≤ runMax (fun i => mh1 M a (U yb r) i ω) n then (1 : ENNReal) else 0)
              ∂(armLaw M a (U yb r)) ∂(predLaw M a yb) := by
            rw [armLaw_shift M hnorm a hA yb hp _ hPm]
            congr 1
            refine lintegral_congr fun r => lintegral_congr fun ω => ?_
            simp only [hiff r ω]
        _ = ∫⁻ r, ENNReal.ofReal (Real.exp (l * c)) * ∫⁻ ω,
              (if c ≤ runMax (fun i => mh1 M a (U yb r) i ω) n then (1 : ENNReal) else 0)
              ∂(armLaw M a (U yb r)) ∂(predLaw M a yb) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ r, ∫⁻ ω, (if c ≤ runMax (fun i => mh1 M a (U yb r) i ω) n then
              ENNReal.ofReal (Real.exp (l * mh1 M a (U yb r) n ω)) else 0)
              ∂(armLaw M a (U yb r)) ∂(predLaw M a yb) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_proper_post M hnorm a hA yb hp] with r hr
            exact ih (U yb r) hr
        _ = _ := by
            rw [armLaw_shift M hnorm a hA yb hp _ hQm]
            refine lintegral_congr fun r => lintegral_congr fun ω => ?_
            simp only [hiff r ω, mh1_succ_cons]

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem max_tail (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (n : ℕ) (σ : ℝ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 = L * n / (yb.2 * (yb.2 + n))) (t : ℝ) (ht : 0 ≤ t) :
    ((armLaw M a yb) {ω | muBar M a yb + t * σ ≤ runMax (fun i => mh1 M a yb i ω) n}).toReal ≤
      Real.exp (-t ^ 2 / 2) := by
  have := armLaw_isProb M L hnorm hsmooth a yb hp
  set l := t / σ with hl
  have hl0 : 0 ≤ l := div_nonneg ht hσ.le
  set c := muBar M a yb + t * σ with hc
  set S := {ω | c ≤ runMax (fun i => mh1 M a yb i ω) n} with hS
  have hRm : Measurable (fun ω => runMax (fun i => mh1 M a yb i ω) n) :=
    measurable_runMax n _ fun i => measurable_mh1 M L hnorm hsmooth a yb i
  have hSm : MeasurableSet S := measurableSet_le measurable_const hRm
  have hd := doob_arm M L hnorm hsmooth a l hl0 c n yb hp
  obtain ⟨-, -, hint, hle, -⟩ := mh1_props M L hnorm hsmooth a yb hp n
  have e1 : ∫⁻ ω, (if c ≤ runMax (fun i => mh1 M a yb i ω) n then (1 : ENNReal) else 0)
      ∂(armLaw M a yb) = armLaw M a yb S := by
    rw [← lintegral_indicator_one hSm]
    refine lintegral_congr fun ω => ?_
    simp only [Set.indicator_apply, hS, Set.mem_setOf_eq, Pi.one_apply]
  have e2 : ∫⁻ ω, (if c ≤ runMax (fun i => mh1 M a yb i ω) n then
      ENNReal.ofReal (Real.exp (l * mh1 M a yb n ω)) else 0) ∂(armLaw M a yb) ≤
      ENNReal.ofReal (Real.exp (l * muBar M a yb + L * n / (yb.2 * (yb.2 + n)) * l ^ 2 / 2)) := by
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (l * mh1 M a yb n ω)) ∂(armLaw M a yb) :=
          lintegral_mono fun ω => by split_ifs <;> simp
      _ = ENNReal.ofReal (∫ ω, Real.exp (l * mh1 M a yb n ω) ∂(armLaw M a yb)) :=
          (ofReal_integral_eq_lintegral_ofReal (hint l)
            (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hle l)
  rw [e1] at hd
  have h3 := hd.trans e2
  have h4 : Real.exp (l * c) * (armLaw M a yb S).toReal ≤
      Real.exp (l * muBar M a yb + L * n / (yb.2 * (yb.2 + n)) * l ^ 2 / 2) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have h5 : (armLaw M a yb S).toReal ≤
      Real.exp (l * muBar M a yb + L * n / (yb.2 * (yb.2 + n)) * l ^ 2 / 2) / Real.exp (l * c) := by
    rw [le_div_iff₀ (Real.exp_pos _)]; linarith
  refine h5.trans (le_of_eq ?_)
  rw [← Real.exp_sub]
  congr 1
  rw [← hσ2, hc, hl]
  field_simp
  ring

/-- Lemma 6 on the single-arm law. -/
theorem lemma6_arm (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (n : ℕ) (z : ℝ) (hz : 0 < z) :
    ∫ ω, max (runMax (fun i => mh1 M a yb i ω) n -
        (muBar M a yb + z * Real.sqrt (L * n / (yb.2 * (yb.2 + n))))) 0 ∂(armLaw M a yb) ≤
      Real.sqrt (L * n / (yb.2 * (yb.2 + n))) / z * Real.exp (-z ^ 2 / 2) := by
  have := armLaw_isProb M L hnorm hsmooth a yb hp
  have hy := hp.1
  set s := L * n / (yb.2 * (yb.2 + n)) with hs
  have hXi : Integrable (fun ω => runMax (fun i => mh1 M a yb i ω) n) (armLaw M a yb) :=
    integrable_runMax _ n _ (fun i => measurable_mh1 M L hnorm hsmooth a yb i)
      (fun i => (mh1_props M L hnorm hsmooth a yb hp i).1)
  by_cases hsp : 0 < s
  · have hσ : 0 < Real.sqrt s := Real.sqrt_pos.mpr hsp
    exact tail_center (armLaw M a yb) _ hXi (muBar M a yb) (Real.sqrt s) hσ
      (fun t ht => max_tail M L hnorm hsmooth a yb hp n (Real.sqrt s) hσ
        (Real.sq_sqrt hsp.le) t ht) z hz
  · push Not at hsp
    rw [Real.sqrt_eq_zero'.mpr hsp]
    simp only [zero_div, zero_mul, mul_zero, add_zero]
    -- every μ̂_i (i ≤ n) equals μ̄ a.s.
    have hsi : ∀ i, i ≤ n → L * i / (yb.2 * (yb.2 + i)) ≤ 0 := by
      intro i hi
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; have : i = 0 := by omega
        subst this; simp
      · have hL : L ≤ 0 := by
          by_contra hL; push Not at hL
          have : 0 < s := by rw [hs]; positivity
          linarith
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hL this)
          (by positivity)
    have hae : ∀ i, ∀ᵐ ω ∂(armLaw M a yb), i ≤ n → mh1 M a yb i ω = muBar M a yb := by
      intro i
      by_cases hi : i ≤ n
      · obtain ⟨h1, h2, -, -, h5⟩ := mh1_props M L hnorm hsmooth a yb hp i
        rw [Real.toNNReal_of_nonpos (hsi i hi)] at h5
        have hz0 := ae_zero_of_subgaussian_zero (armLaw M a yb) _ h5
          (h1.sub (integrable_const _)) (by rw [integral_sub h1 (integrable_const _), h2]; simp)
        filter_upwards [hz0] with ω hω _
        simpa [sub_eq_zero] using hω
      · exact Filter.Eventually.of_forall fun ω h => absurd h hi
    rw [← ae_all_iff] at hae
    refine integral_nonpos_of_ae ?_
    filter_upwards [hae] with ω hω
    simp only [Pi.zero_apply]
    refine max_le ?_ le_rfl
    rw [runMax_eq_sup']
    have : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i => mh1 M a yb i ω) ≤ muBar M a yb :=
      Finset.sup'_le _ _ fun i hi => (hω i (by simp at hi; omega)).le
    linarith

/-- Lemma 6 (maximal sub-Gaussian tail for the posterior-mean path). -/
theorem lemma6_main (M : NEFModel K) (L ν : ℝ) (ξ : Fin K → ℝ)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hprior : ∀ b, IsProperPrior M b (ξ b, ν)) (a : Fin K) (n : ℕ) :
    ∀ z : ℝ, 0 < z →
      ∫ ω, max ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun i => muHat M (fun b => (ξ b, ν)) a i ω)
          - (muBar M a (ξ a, ν) + z * Real.sqrt (L * n / (ν * (ν + n))))) 0
        ∂(I M (fun b => (ξ b, ν)))
      ≤ Real.sqrt (L * n / (ν * (ν + n))) / z * Real.exp (-z ^ 2 / 2) := by
  intro z hz
  set F : ℝ × (ℕ → ℝ) → ℝ := fun x => max (runMax (fun i => mh1 M a (ξ a, ν) i x) n -
    (muBar M a (ξ a, ν) + z * Real.sqrt (L * n / (ν * (ν + n))))) 0 with hF
  have hFm : Measurable F :=
    ((measurable_runMax n _ fun i => measurable_mh1 M L hnorm hsmooth a (ξ a, ν) i).sub
      measurable_const).max measurable_const
  have e : ∀ ω : Outcome K, max ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun i => muHat M (fun b => (ξ b, ν)) a i ω)
          - (muBar M a (ξ a, ν) + z * Real.sqrt (L * n / (ν * (ν + n))))) 0 = F (ω a) := by
    intro ω
    rw [hF]
    simp only
    rw [runMax_eq_sup']
    rfl
  simp_rw [e]
  rw [integral_I_eval M L hnorm hsmooth (fun b => (ξ b, ν)) hprior a F hFm]
  exact lemma6_arm M L hnorm hsmooth a (ξ a, ν) (hprior a) n z hz

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem runMax_shift_s (M : NEFModel K) (a : Fin K) (yb : ℝ × ℝ) (s r : ℝ) (n : ℕ)
    (ω : ℝ × (ℕ → ℝ)) :
    runMax (fun i => s * mh1 M a yb i (ω.1, consR (r, ω.2))) (n + 1) =
      max (s * muBar M a yb) (runMax (fun i => s * mh1 M a (U yb r) i ω) n) := by
  rw [runMax, mh1_zero]
  congr 2
  funext i
  rw [mh1_succ_cons]

/-- Doob's maximal inequality for `exp(l s μ̂_i)`, any sign `s`. -/
theorem doob_arm_s (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (s l : ℝ) (hl : 0 ≤ l) (c : ℝ) (n : ℕ) :
    ∀ yb, IsProperPrior M a yb →
      ENNReal.ofReal (Real.exp (l * c)) *
        ∫⁻ ω, (if c ≤ runMax (fun i => s * mh1 M a yb i ω) n then (1 : ENNReal) else 0)
          ∂(armLaw M a yb) ≤
      ∫⁻ ω, (if c ≤ runMax (fun i => s * mh1 M a yb i ω) n then
        ENNReal.ofReal (Real.exp (l * (s * mh1 M a yb n ω))) else 0) ∂(armLaw M a yb) := by
  have hA : Measurable (M.A a) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A a) from (hsmooth a).1)).1.continuous.measurable
  have hR : ∀ yb' m, Measurable (fun ω => runMax (fun i => s * mh1 M a yb' i ω) m) := fun yb' m =>
    measurable_runMax m _ fun i => measurable_const.mul (measurable_mh1 M L hnorm hsmooth a yb' i)
  have hE : ∀ yb' m, Measurable (fun ω => ENNReal.ofReal (Real.exp (l * (s * mh1 M a yb' m ω)))) :=
    fun yb' m => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.mul (measurable_mh1 M L hnorm hsmooth a yb' m))))
  induction n with
  | zero =>
    intro yb hp
    have := armLaw_isProb M L hnorm hsmooth a yb hp
    simp only [runMax, mh1_zero]
    by_cases hc : c ≤ s * muBar M a yb
    · simp only [if_pos hc, lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hl))
    · simp [if_neg hc]
  | succ n ih =>
    intro yb hp
    have := armLaw_isProb M L hnorm hsmooth a yb hp
    by_cases hc : c ≤ s * muBar M a yb
    · have hall : ∀ ω, c ≤ runMax (fun i => s * mh1 M a yb i ω) (n + 1) := fun ω => by
        rw [runMax, mh1_zero]; exact le_max_of_le_left hc
      simp only [hall, if_true, lintegral_const, measure_univ, mul_one]
      obtain ⟨hi, hm, -⟩ := mh1_props M L hnorm hsmooth a yb hp (n + 1)
      have hj := lint_exp_ge _ _ hi (l * s)
      rw [hm] at hj
      simp_rw [mul_assoc] at hj
      refine le_trans ?_ hj
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hl))
    · push Not at hc
      have hiff : ∀ r ω, (c ≤ runMax (fun i => s * mh1 M a yb i (ω.1, consR (r, ω.2))) (n + 1)) ↔
          c ≤ runMax (fun i => s * mh1 M a (U yb r) i ω) n := by
        intro r ω
        rw [runMax_shift_s, le_max_iff]
        constructor
        · rintro (h | h)
          · exact absurd h (not_le.mpr hc)
          · exact h
        · exact Or.inr
      have hPm : Measurable (fun ω => if c ≤ runMax (fun i => s * mh1 M a yb i ω) (n + 1) then
          (1 : ENNReal) else 0) :=
        Measurable.ite (measurableSet_le measurable_const (hR yb (n + 1))) measurable_const
          measurable_const
      have hQm : Measurable (fun ω => if c ≤ runMax (fun i => s * mh1 M a yb i ω) (n + 1) then
          ENNReal.ofReal (Real.exp (l * (s * mh1 M a yb (n + 1) ω))) else 0) :=
        Measurable.ite (measurableSet_le measurable_const (hR yb (n + 1))) (hE yb (n + 1))
          measurable_const
      calc ENNReal.ofReal (Real.exp (l * c)) *
            ∫⁻ ω, (if c ≤ runMax (fun i => s * mh1 M a yb i ω) (n + 1) then (1 : ENNReal) else 0)
              ∂(armLaw M a yb)
          = ENNReal.ofReal (Real.exp (l * c)) * ∫⁻ r, ∫⁻ ω,
              (if c ≤ runMax (fun i => s * mh1 M a (U yb r) i ω) n then (1 : ENNReal) else 0)
              ∂(armLaw M a (U yb r)) ∂(predLaw M a yb) := by
            rw [armLaw_shift M hnorm a hA yb hp _ hPm]
            congr 1
            refine lintegral_congr fun r => lintegral_congr fun ω => ?_
            simp only [hiff r ω]
        _ = ∫⁻ r, ENNReal.ofReal (Real.exp (l * c)) * ∫⁻ ω,
              (if c ≤ runMax (fun i => s * mh1 M a (U yb r) i ω) n then (1 : ENNReal) else 0)
              ∂(armLaw M a (U yb r)) ∂(predLaw M a yb) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ r, ∫⁻ ω, (if c ≤ runMax (fun i => s * mh1 M a (U yb r) i ω) n then
              ENNReal.ofReal (Real.exp (l * (s * mh1 M a (U yb r) n ω))) else 0)
              ∂(armLaw M a (U yb r)) ∂(predLaw M a yb) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_proper_post M hnorm a hA yb hp] with r hr
            exact ih (U yb r) hr
        _ = _ := by
            rw [armLaw_shift M hnorm a hA yb hp _ hQm]
            refine lintegral_congr fun r => lintegral_congr fun ω => ?_
            simp only [hiff r ω, mh1_succ_cons]

theorem max_tail_s (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (n : ℕ) (s : ℝ) (hs : s ^ 2 = 1)
    (σ : ℝ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 = L * n / (yb.2 * (yb.2 + n))) (t : ℝ) (ht : 0 ≤ t) :
    ((armLaw M a yb) {ω | s * muBar M a yb + t * σ ≤
      runMax (fun i => s * mh1 M a yb i ω) n}).toReal ≤ Real.exp (-t ^ 2 / 2) := by
  have := armLaw_isProb M L hnorm hsmooth a yb hp
  set l := t / σ with hl
  have hl0 : 0 ≤ l := div_nonneg ht hσ.le
  set c := s * muBar M a yb + t * σ with hc
  set S := {ω | c ≤ runMax (fun i => s * mh1 M a yb i ω) n} with hS
  have hRm : Measurable (fun ω => runMax (fun i => s * mh1 M a yb i ω) n) :=
    measurable_runMax n _ fun i => measurable_const.mul (measurable_mh1 M L hnorm hsmooth a yb i)
  have hSm : MeasurableSet S := measurableSet_le measurable_const hRm
  have hd := doob_arm_s M L hnorm hsmooth a s l hl0 c n yb hp
  obtain ⟨-, -, hint, hle, -⟩ := mh1_props M L hnorm hsmooth a yb hp n
  have e1 : ∫⁻ ω, (if c ≤ runMax (fun i => s * mh1 M a yb i ω) n then (1 : ENNReal) else 0)
      ∂(armLaw M a yb) = armLaw M a yb S := by
    rw [← lintegral_indicator_one hSm]
    refine lintegral_congr fun ω => ?_
    simp only [Set.indicator_apply, hS, Set.mem_ofPred_eq, Pi.one_apply]
  have e2 : ∫⁻ ω, (if c ≤ runMax (fun i => s * mh1 M a yb i ω) n then
      ENNReal.ofReal (Real.exp (l * (s * mh1 M a yb n ω))) else 0) ∂(armLaw M a yb) ≤
      ENNReal.ofReal (Real.exp ((l * s) * muBar M a yb +
        L * n / (yb.2 * (yb.2 + n)) * (l * s) ^ 2 / 2)) := by
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((l * s) * mh1 M a yb n ω)) ∂(armLaw M a yb) :=
          lintegral_mono fun ω => by
            split_ifs
            · rw [mul_assoc]
            · simp
      _ = ENNReal.ofReal (∫ ω, Real.exp ((l * s) * mh1 M a yb n ω) ∂(armLaw M a yb)) :=
          (ofReal_integral_eq_lintegral_ofReal (hint (l * s))
            (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hle (l * s))
  rw [e1] at hd
  have h3 := hd.trans e2
  have h4 : Real.exp (l * c) * (armLaw M a yb S).toReal ≤
      Real.exp ((l * s) * muBar M a yb + L * n / (yb.2 * (yb.2 + n)) * (l * s) ^ 2 / 2) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have h5 : (armLaw M a yb S).toReal ≤
      Real.exp ((l * s) * muBar M a yb + L * n / (yb.2 * (yb.2 + n)) * (l * s) ^ 2 / 2) /
        Real.exp (l * c) := by
    rw [le_div_iff₀ (Real.exp_pos _)]; linarith
  refine h5.trans (le_of_eq ?_)
  rw [← Real.exp_sub]
  congr 1
  rw [mul_pow, hs, mul_one, ← hσ2, hc, hl]
  field_simp
  ring

/-- Lemma 6 on the single-arm law, for the path maximum of `s · μ̂` (`s = ±1`). -/
theorem lemma6_arm_s (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) (n : ℕ) (s : ℝ) (hs : s ^ 2 = 1)
    (z : ℝ) (hz : 0 < z) :
    ∫ ω, max (runMax (fun i => s * mh1 M a yb i ω) n -
        (s * muBar M a yb + z * Real.sqrt (L * n / (yb.2 * (yb.2 + n))))) 0 ∂(armLaw M a yb) ≤
      Real.sqrt (L * n / (yb.2 * (yb.2 + n))) / z * Real.exp (-z ^ 2 / 2) := by
  have := armLaw_isProb M L hnorm hsmooth a yb hp
  have hy := hp.1
  set v := L * n / (yb.2 * (yb.2 + n)) with hv
  have hXi : Integrable (fun ω => runMax (fun i => s * mh1 M a yb i ω) n) (armLaw M a yb) :=
    integrable_runMax _ n _ (fun i => measurable_const.mul (measurable_mh1 M L hnorm hsmooth a yb i))
      (fun i => (mh1_props M L hnorm hsmooth a yb hp i).1.const_mul s)
  by_cases hsp : 0 < v
  · have hσ : 0 < Real.sqrt v := Real.sqrt_pos.mpr hsp
    exact tail_center (armLaw M a yb) _ hXi (s * muBar M a yb) (Real.sqrt v) hσ
      (fun t ht => max_tail_s M L hnorm hsmooth a yb hp n s hs (Real.sqrt v) hσ
        (Real.sq_sqrt hsp.le) t ht) z hz
  · push Not at hsp
    rw [Real.sqrt_eq_zero'.mpr hsp]
    simp only [zero_div, zero_mul, mul_zero, add_zero]
    have hsi : ∀ i, i ≤ n → L * i / (yb.2 * (yb.2 + i)) ≤ 0 := by
      intro i hi
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; have : i = 0 := by omega
        subst this; simp
      · have hL : L ≤ 0 := by
          by_contra hL; push Not at hL
          have : 0 < v := by rw [hv]; positivity
          linarith
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hL this)
          (by positivity)
    have hae : ∀ i, ∀ᵐ ω ∂(armLaw M a yb), i ≤ n → mh1 M a yb i ω = muBar M a yb := by
      intro i
      by_cases hi : i ≤ n
      · obtain ⟨h1, h2, -, -, h5⟩ := mh1_props M L hnorm hsmooth a yb hp i
        rw [Real.toNNReal_of_nonpos (hsi i hi)] at h5
        have hz0 := ae_zero_of_subgaussian_zero (armLaw M a yb) _ h5
          (h1.sub (integrable_const _)) (by rw [integral_sub h1 (integrable_const _), h2]; simp)
        filter_upwards [hz0] with ω hω _
        simpa [sub_eq_zero] using hω
      · exact Filter.Eventually.of_forall fun ω h => absurd h hi
    rw [← ae_all_iff] at hae
    refine integral_nonpos_of_ae ?_
    filter_upwards [hae] with ω hω
    simp only [Pi.zero_apply]
    refine max_le ?_ le_rfl
    rw [runMax_eq_sup']
    have : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i => s * mh1 M a yb i ω) ≤ s * muBar M a yb :=
      Finset.sup'_le _ _ fun i hi => by rw [hω i (by simp at hi; omega)]
    linarith

/-- Lemma 6 under `ℐ(y)` for any proper belief and either sign. -/
theorem lemma6_I_s (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) (n : ℕ)
    (s : ℝ) (hs : s ^ 2 = 1) (z : ℝ) (hz : 0 < z) :
    ∫ ω, max (runMax (fun i => s * muHat M y a i ω) n -
        (s * muBar M a (y a) + z * Real.sqrt (L * n / ((y a).2 * ((y a).2 + n))))) 0 ∂(I M y) ≤
      Real.sqrt (L * n / ((y a).2 * ((y a).2 + n))) / z * Real.exp (-z ^ 2 / 2) := by
  set F : ℝ × (ℕ → ℝ) → ℝ := fun x => max (runMax (fun i => s * mh1 M a (y a) i x) n -
    (s * muBar M a (y a) + z * Real.sqrt (L * n / ((y a).2 * ((y a).2 + n))))) 0 with hF
  have hFm : Measurable F :=
    ((measurable_runMax n _ fun i => measurable_const.mul
      (measurable_mh1 M L hnorm hsmooth a (y a) i)).sub measurable_const).max measurable_const
  have e : ∀ ω : Outcome K, max (runMax (fun i => s * muHat M y a i ω) n -
        (s * muBar M a (y a) + z * Real.sqrt (L * n / ((y a).2 * ((y a).2 + n))))) 0 = F (ω a) := by
    intro ω; rfl
  simp_rw [e]
  rw [integral_I_eval M L hnorm hsmooth y hall a F hFm]
  exact lemma6_arm_s M L hnorm hsmooth a (y a) (hall a) n s hs z hz

end InfoRelaxTS.Gap

open InfoRelaxTS.Gap in
theorem solution {K : ℕ} (M : NEFModel K) (L : ℝ)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) (n : ℕ)
    (s : ℝ) (hs : s ^ 2 = 1) :
    ∀ z : ℝ, 0 < z →
      ∫ ω, max ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun i => s * muHat M y a i ω)
          - (s * muBar M a (y a) + z * Real.sqrt (L * n / ((y a).2 * ((y a).2 + n))))) 0 ∂(I M y)
      ≤ Real.sqrt (L * n / ((y a).2 * ((y a).2 + n))) / z * Real.exp (-z ^ 2 / 2) := by
  intro z hz
  have h := InfoRelaxTS.Gap.lemma6_I_s M L hnorm hsmooth y hall a n s hs z hz
  simp_rw [InfoRelaxTS.Gap.runMax_eq_sup'] at h
  exact h
