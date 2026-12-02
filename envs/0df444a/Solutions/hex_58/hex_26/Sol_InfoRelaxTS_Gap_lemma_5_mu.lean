-- Prove2me | solution 1 for InfoRelaxTS.Gap.lemma_5_mu
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:47:34.287354+00:00
-- url     : https://prove2.me/submissions/1be5a429-0291-4360-aa9d-bb764e77eef2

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

theorem lemma_5_mu_aux {K : ℕ} (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) :
    IsProbabilityMeasure (prior M a yb) ∧ Integrable (mu M a) (prior M a yb) ∧
    muBar M a yb = yb.1 / yb.2 ∧
    HasSubgaussianMGF (fun θ => mu M a θ - muBar M a yb) (Real.toNNReal (L / yb.2))
      (prior M a yb) := by
  haveI := prior_isProb M a yb hp
  have hb := subgaussian_of_mgf_bound (prior M a yb) (mu M a) (yb.1 / yb.2) (L / yb.2)
    (fun t => (mu_exp_moment M L hnorm hsmooth a yb hp t).1)
    (fun t => by
      have := (mu_exp_moment M L hnorm hsmooth a yb hp t).2
      convert this using 2; ring)
  obtain ⟨hi, hm, hs⟩ := hb
  have hmb : muBar M a yb = yb.1 / yb.2 := hm
  refine ⟨inferInstance, hi, hmb, ?_⟩
  rw [hmb]; exact hs

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory InfoRelaxTS.Gap in
theorem solution {K : ℕ} (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (a : Fin K) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) :
    IsProbabilityMeasure (prior M a yb) ∧ Integrable (mu M a) (prior M a yb) ∧
    muBar M a yb = yb.1 / yb.2 ∧
    HasSubgaussianMGF (fun θ => mu M a θ - muBar M a yb) (Real.toNNReal (L / yb.2))
      (prior M a yb) :=
  InfoRelaxTS.Gap.lemma_5_mu_aux M L hnorm hsmooth a yb hp
