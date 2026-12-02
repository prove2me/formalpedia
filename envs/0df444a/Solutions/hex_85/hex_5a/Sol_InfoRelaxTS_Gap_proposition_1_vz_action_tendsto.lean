-- Prove2me | solution 1 for InfoRelaxTS.Gap.proposition_1_vz_action_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:54:02.325891+00:00
-- url     : https://prove2.me/submissions/e076f4f3-bd77-4d1c-b258-9182bd282f3e

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting
import Theorems.hex_58.hex_26.Thm_InfoRelaxTS_Gap_lemma_5_mu
import Theorems.hex_0f.hex_25.Thm_InfoRelaxTS_Gap_corollary_3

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

theorem integral_comp_sel (P : Measure (Fin K → ℝ)) [IsProbabilityMeasure P]
    (A : (Fin K → ℝ) → Fin K) (hA : Measurable A) (f : Fin K → ℝ) :
    ∫ θ, f (A θ) ∂P = ∑ a, ((P.map A) {a}).toReal * f a := by
  rw [← integral_map hA.aemeasurable (by fun_prop)]
  haveI : IsProbabilityMeasure (P.map A) := Measure.isProbabilityMeasure_map hA.aemeasurable
  rw [integral_fintype (Integrable.of_finite)]
  rfl

/-- Per-step bound for Thompson sampling at a proper belief. -/
theorem ts_step [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (sel : (Fin K → ℝ) → Fin K) (hsel : IsArgmaxSel sel)
    (hsel_meas : Measurable sel) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (c : ℝ) (hc : 0 < c) (n : ℕ) :
    (∑ a, (tsPol M sel n y {a}).toReal = 1) ∧
    (∫ θ, maxArm (fun b => mu M b (θ b)) ∂(priorLaw M y)) -
        ∑ a, (tsPol M sel n y {a}).toReal * muBar M a (y a) ≤
      ∑ b, Real.sqrt (L / (y b).2) / c * Real.exp (-c ^ 2 / 2) +
        c * ∑ a, (tsPol M sel n y {a}).toReal * Real.sqrt (L / (y a).2) := by
  have hprob : ∀ b, IsProbabilityMeasure (prior M b (y b)) := fun b =>
    (lemma_5_mu M L hnorm hsmooth b (y b) (hall b)).1
  haveI hP : IsProbabilityMeasure (priorLaw M y) := by unfold priorLaw; infer_instance
  set Astar : (Fin K → ℝ) → Fin K := fun θ => sel fun b => mu M b (θ b) with hAstar
  have hAm : Measurable Astar := hsel_meas.comp (measurable_pi_lambda _ fun b =>
      (measurable_mu M L hnorm hsmooth b).comp (measurable_pi_apply b))
  have hts : tsPol M sel n y = (priorLaw M y).map Astar := rfl
  have key := integral_comp_sel (priorLaw M y) Astar hAm
  rw [hts]
  refine ⟨?_, ?_⟩
  · have := key (fun _ => 1)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    exact this.symm
  set σ : Fin K → ℝ := fun b => Real.sqrt (L / (y b).2) with hσ
  set err : Fin K → ℝ → ℝ := fun b x => max (mu M b x - muBar M b (y b) - c * σ b) 0 with herr
  have hμbar := key (fun a => muBar M a (y a))
  have hσs := key σ
  rw [← hμbar, ← hσs, ← integral_const_mul]
  obtain ⟨hgi, -⟩ := integrable_maxArm_mu M L hnorm hsmooth y hall
  haveI : IsProbabilityMeasure ((priorLaw M y).map Astar) :=
    Measure.isProbabilityMeasure_map hAm.aemeasurable
  have hbi : Integrable (fun θ : Fin K → ℝ => muBar M (Astar θ) (y (Astar θ))) (priorLaw M y) :=
    (Integrable.of_finite (μ := (priorLaw M y).map Astar) (f := fun a => muBar M a (y a))).comp_measurable hAm
  have hσi : Integrable (fun θ : Fin K → ℝ => c * σ (Astar θ)) (priorLaw M y) :=
    ((Integrable.of_finite (μ := (priorLaw M y).map Astar) (f := σ)).comp_measurable hAm).const_mul c
  have herri : ∀ b, Integrable (fun θ : Fin K → ℝ => err b (θ b)) (priorLaw M y) := by
    intro b
    rw [priorLaw_eq_pi M y hprob]
    exact integrable_comp_eval (err_bound M L hnorm hsmooth b (y b) (hall b) c hc).1
  have hsumi : Integrable (fun θ : Fin K → ℝ => ∑ b, err b (θ b)) (priorLaw M y) :=
    integrable_finset_sum _ fun b _ => herri b
  rw [← integral_sub hgi hbi]
  calc ∫ θ, (maxArm (fun b => mu M b (θ b)) - muBar M (Astar θ) (y (Astar θ))) ∂(priorLaw M y)
      ≤ ∫ θ, ((∑ b, err b (θ b)) + c * σ (Astar θ)) ∂(priorLaw M y) := by
        refine integral_mono (hgi.sub hbi) (hsumi.add hσi) fun θ => ?_
        simp only
        rw [maxArm_eq_sel sel hsel]
        have h1 : mu M (Astar θ) (θ (Astar θ)) - muBar M (Astar θ) (y (Astar θ)) ≤
            err (Astar θ) (θ (Astar θ)) + c * σ (Astar θ) := by
          simp only [herr]
          have := le_max_left (mu M (Astar θ) (θ (Astar θ)) - muBar M (Astar θ) (y (Astar θ)) -
            c * σ (Astar θ)) 0
          linarith
        have h2 : err (Astar θ) (θ (Astar θ)) ≤ ∑ b, err b (θ b) :=
          Finset.single_le_sum (f := fun b => err b (θ b)) (fun b _ => le_max_right _ _)
            (Finset.mem_univ _)
        show mu M (Astar θ) (θ (Astar θ)) - muBar M (Astar θ) (y (Astar θ)) ≤ _
        linarith
    _ = ∑ b, ∫ θ, err b (θ b) ∂(priorLaw M y) + ∫ θ, c * σ (Astar θ) ∂(priorLaw M y) := by
        rw [integral_add hsumi hσi, integral_finset_sum _ fun b _ => herri b]
    _ ≤ ∑ b, Real.sqrt (L / (y b).2) / c * Real.exp (-c ^ 2 / 2) +
          ∫ θ, c * σ (Astar θ) ∂(priorLaw M y) := by
        gcongr with b
        rw [priorLaw_eq_pi M y hprob, integral_comp_eval
          (err_bound M L hnorm hsmooth b (y b) (hall b) c hc).1.aestronglyMeasurable]
        exact (err_bound M L hnorm hsmooth b (y b) (hall b) c hc).2

end InfoRelaxTS.Gap

namespace InfoRelaxTS.Gap

/-- Potential of an arm pulled `k` times: `ψ(0) = 0`, `ψ(k) = √(L/ν) + 2√L √(k-1)`. -/
noncomputable def psiP (L ν : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else Real.sqrt (L / ν) + 2 * Real.sqrt L * Real.sqrt ((k : ℝ) - 1)

theorem inv_sqrt_le_two_mul_sub (k : ℝ) (hk : 1 ≤ k) :
    1 / Real.sqrt k ≤ 2 * (Real.sqrt k - Real.sqrt (k - 1)) := by
  have ha := Real.sq_sqrt (show (0:ℝ) ≤ k by linarith)
  have hb := Real.sq_sqrt (show (0:ℝ) ≤ k - 1 by linarith)
  have ha0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 ≤ Real.sqrt (k - 1) := Real.sqrt_nonneg _
  have hab : Real.sqrt (k - 1) ≤ Real.sqrt k := Real.sqrt_le_sqrt (by linarith)
  rw [div_le_iff₀ ha0]
  nlinarith

theorem psiP_step (L ν : ℝ) (hν : 0 < ν) (k : ℕ) :
    Real.sqrt (L / (ν + k)) ≤ psiP L ν (k + 1) - psiP L ν k := by
  by_cases hL : 0 ≤ L
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [psiP]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [psiP, Nat.add_one_ne_zero, if_false, Nat.pos_iff_ne_zero.mp hk]
      push_cast
      simp only [add_sub_cancel_right]
      have e1 : Real.sqrt (L / (ν + k)) ≤ Real.sqrt L * (1 / Real.sqrt k) := by
        rw [Real.sqrt_div' _ (by positivity), mul_one_div]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by linarith))
          (Real.sqrt_le_sqrt (by linarith))
      have e2 := mul_le_mul_of_nonneg_left (inv_sqrt_le_two_mul_sub k hk1) (Real.sqrt_nonneg L)
      linarith
  · push Not at hL
    have h1 : Real.sqrt (L / (ν + k)) = 0 :=
      Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg hL.le (by positivity))
    have h2 : Real.sqrt (L / ν) = 0 := Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg hL.le hν.le)
    have h3 : Real.sqrt L = 0 := Real.sqrt_eq_zero'.mpr hL.le
    simp [psiP, h1, h2, h3]

theorem psiP_le (L ν : ℝ) (k : ℕ) :
    psiP L ν k ≤ Real.sqrt (L / ν) + 2 * Real.sqrt L * Real.sqrt k := by
  unfold psiP
  split_ifs with h
  · subst h; simp
  · gcongr; linarith

theorem sum_sqrt_le {K : ℕ} (N : Fin K → ℕ) :
    ∑ b, Real.sqrt (N b) ≤ Real.sqrt ((K : ℝ) * ∑ b, (N b : ℝ)) := by
  apply Real.le_sqrt_of_sq_le
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun b => Real.sqrt (N b))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at this
  simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)] at this
  exact this

theorem Psi_le {K : ℕ} (L ν : ℝ) (N : Fin K → ℕ) :
    ∑ b, psiP L ν (N b) ≤
      K * Real.sqrt (L / ν) + 2 * Real.sqrt L * Real.sqrt ((K : ℝ) * ∑ b, (N b : ℝ)) := by
  calc ∑ b, psiP L ν (N b) ≤ ∑ b, (Real.sqrt (L / ν) + 2 * Real.sqrt L * Real.sqrt (N b)) :=
        Finset.sum_le_sum fun b _ => psiP_le L ν (N b)
    _ = K * Real.sqrt (L / ν) + 2 * Real.sqrt L * ∑ b, Real.sqrt (N b) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ _ := by gcongr; exact sum_sqrt_le N

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

/-- Shorthands. -/
noncomputable def mT [NeZero K] (M : NEFModel K) (y : Fin K → ℝ × ℝ) : ℝ :=
  ∫ θ, maxArm (fun b => mu M b (θ b)) ∂(priorLaw M y)

noncomputable def aT (M : NEFModel K) (y : Fin K → ℝ × ℝ) : ℝ :=
  ∫ θ, ∑ b, |mu M b (θ b)| ∂(priorLaw M y)

theorem predLaw_isProb (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) (hp : IsProperPrior M a yb) :
    IsProbabilityMeasure (predLaw M a yb) := by
  haveI := prior_isProb M a yb hp
  haveI := rewardLaw_isProb M hnorm a
  constructor
  unfold predLaw
  rw [Measure.bind_apply MeasurableSet.univ (measurable_rewardLaw M hnorm a hA).aemeasurable]
  simp

theorem abs_muBar_le_aT (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) :
    |muBar M a (y a)| ≤ aT M y := by
  have hprob : ∀ b, IsProbabilityMeasure (prior M b (y b)) := fun b =>
    (lemma_5_mu M L hnorm hsmooth b (y b) (hall b)).1
  have hb : ∀ b, Integrable (fun θ : Fin K → ℝ => mu M b (θ b)) (Measure.pi fun b => prior M b (y b)) :=
    fun b => integrable_comp_eval (lemma_5_mu M L hnorm hsmooth b (y b) (hall b)).2.1
  unfold aT muBar
  rw [priorLaw_eq_pi M y hprob]
  calc |∫ θ, mu M a θ ∂(prior M a (y a))| ≤ ∫ θ, |mu M a θ| ∂(prior M a (y a)) :=
        abs_integral_le_integral_abs
    _ = ∫ θ : Fin K → ℝ, |mu M a (θ a)| ∂(Measure.pi fun b => prior M b (y b)) := by
        exact (integral_comp_eval (μ := fun b => prior M b (y b)) (i := a) (f := fun x => |mu M a x|)
          (lemma_5_mu M L hnorm hsmooth a (y a) (hall a)).2.1.abs.aestronglyMeasurable).symm
    _ ≤ _ := integral_mono (hb a).abs (integrable_finset_sum _ fun b _ => (hb b).abs)
        fun θ => Finset.single_le_sum (f := fun b => |mu M b (θ b)|) (fun b _ => abs_nonneg _)
          (Finset.mem_univ a)

/-- Per-arm consequences of the induction hypothesis. -/
theorem arm_step [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (p : Policy K) (hpm : ∀ n a, Measurable (fun y => (p n y {a}).toReal))
    (n : ℕ) (B : (Fin K → ℕ) → ℝ) (ν : ℝ)
    (IH : ∀ (y : Fin K → ℝ × ℝ) (N : Fin K → ℕ), (∀ b, IsProperPrior M b (y b)) →
      (∀ b, (y b).2 = ν + N b) → |V M p n y| ≤ n * aT M y ∧ n * mT M y - V M p n y ≤ B N)
    (y : Fin K → ℝ × ℝ) (N : Fin K → ℕ) (hall : ∀ b, IsProperPrior M b (y b))
    (hN : ∀ b, (y b).2 = ν + N b) (a : Fin K) :
    |∫ r, V M p n (Function.update y a (U (y a) r)) ∂(predLaw M a (y a))| ≤ n * aT M y ∧
    n * mT M y - ∫ r, V M p n (Function.update y a (U (y a) r)) ∂(predLaw M a (y a)) ≤
      B (Function.update N a (N a + 1)) := by
  have hA : ∀ b, Measurable (M.A b) := fun b => (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A b) from (hsmooth b).1)).1.continuous.measurable
  haveI := predLaw_isProb M hnorm a (hA a) (y a) (hall a)
  set pr := predLaw M a (y a)
  set y' : ℝ → Fin K → ℝ × ℝ := fun r => Function.update y a (U (y a) r) with hy'
  set N' := Function.update N a (N a + 1)
  have hgood : ∀ᵐ r ∂pr, (∀ b, IsProperPrior M b (y' r b)) ∧ (∀ b, (y' r b).2 = ν + N' b) := by
    filter_upwards [ae_proper_post M hnorm a (hA a) (y a) (hall a)] with r hr
    refine ⟨fun b => ?_, fun b => ?_⟩
    · by_cases h : b = a
      · subst h; simpa [y'] using hr
      · simpa [y', Function.update_of_ne h] using hall b
    · by_cases h : b = a
      · subst h; simp [y', N', U, hN]; ring
      · simpa [y', N', Function.update_of_ne h] using hN b
  obtain ⟨hgi, hai⟩ := integrable_maxArm_mu M L hnorm hsmooth y hall
  have hgm : Measurable (fun θ : Fin K → ℝ => maxArm (fun b => mu M b (θ b))) :=
    measurable_maxArm.comp (measurable_pi_lambda _ fun b =>
      (measurable_mu M L hnorm hsmooth b).comp (measurable_pi_apply b))
  have ham : Measurable (fun θ : Fin K → ℝ => ∑ b, |mu M b (θ b)|) :=
    Finset.measurable_sum _ fun b _ => ((measurable_mu M L hnorm hsmooth b).comp
      (measurable_pi_apply b)).abs
  obtain ⟨-, hmi, hmeq⟩ := priorLaw_mixture M hnorm hA y hall a _ hgm hgi
  obtain ⟨-, hAi, hAeq⟩ := priorLaw_mixture M hnorm hA y hall a _ ham hai
  have hVm : Measurable (fun r => V M p n (y' r)) := by
    refine (measurable_V M L hnorm hsmooth p hpm n).comp ?_
    simp only [y', U]; fun_prop
  have hVbd : ∀ᵐ r ∂pr, |V M p n (y' r)| ≤ n * aT M (y' r) := by
    filter_upwards [hgood] with r hr
    exact (IH (y' r) N' hr.1 hr.2).1
  have hVi : Integrable (fun r => V M p n (y' r)) pr := by
    refine Integrable.mono' (hAi.const_mul n) hVm.aestronglyMeasurable ?_
    filter_upwards [hVbd] with r hr
    rw [Real.norm_eq_abs]; unfold aT at hr; exact hr
  constructor
  · calc |∫ r, V M p n (y' r) ∂pr| ≤ ∫ r, |V M p n (y' r)| ∂pr := abs_integral_le_integral_abs
      _ ≤ ∫ r, (n : ℝ) * aT M (y' r) ∂pr :=
          integral_mono_ae hVi.abs (by unfold aT; exact hAi.const_mul n) hVbd
      _ = n * aT M y := by
          rw [integral_const_mul]; unfold aT; rw [hAeq]
  · have hmix : (n : ℝ) * mT M y = ∫ r, (n : ℝ) * mT M (y' r) ∂pr := by
      rw [integral_const_mul]; unfold mT; rw [hmeq]
    rw [hmix, ← integral_sub (by unfold mT; exact hmi.const_mul n) hVi]
    calc ∫ r, ((n : ℝ) * mT M (y' r) - V M p n (y' r)) ∂pr ≤ ∫ r, B N' ∂pr := by
          refine integral_mono_ae ((by unfold mT; exact hmi.const_mul n : Integrable _ pr).sub hVi)
            (integrable_const _) ?_
          filter_upwards [hgood] with r hr
          exact (IH (y' r) N' hr.1 hr.2).2
      _ = B N' := by simp

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem tail_subG {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (m v : ℝ) (hXi : Integrable X μ) (hmean : ∫ ω, X ω ∂μ = m)
    (hsg : HasSubgaussianMGF (fun ω => X ω - m) (Real.toNNReal v) μ) (c : ℝ) (hc : 0 < c) :
    Integrable (fun ω => max (X ω - m - c * Real.sqrt v) 0) μ ∧
    ∫ ω, max (X ω - m - c * Real.sqrt v) 0 ∂μ ≤ Real.sqrt v / c * Real.exp (-c ^ 2 / 2) := by
  have hint : Integrable (fun ω => max (X ω - m - c * Real.sqrt v) 0) μ :=
    (hXi.sub (integrable_const _)).sub (integrable_const _) |>.sup (integrable_const 0)
  refine ⟨hint, ?_⟩
  by_cases hv : 0 < v
  · set σ := Real.sqrt v
    have hσ : 0 < σ := Real.sqrt_pos.mpr hv
    have hsg' : HasSubgaussianMGF (fun ω => X ω - ∫ x, X x ∂μ) ⟨σ ^ 2, sq_nonneg σ⟩ μ := by
      have he : (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) = Real.toNNReal v := by
        apply NNReal.eq
        show σ ^ 2 = (Real.toNNReal v : ℝ)
        rw [Real.coe_toNNReal _ hv.le, Real.sq_sqrt hv.le]
      rw [he, hmean]; exact hsg
    have := (corollary_3 μ X σ hσ hsg').2 c hc
    rw [hmean] at this
    have e : ∀ ω, X ω - m - c * σ = X ω - (m + c * σ) := fun ω => by ring
    simp_rw [e]; exact this
  · push Not at hv
    have hs0 : Real.sqrt v = 0 := Real.sqrt_eq_zero'.mpr hv
    have h0 : Real.toNNReal v = 0 := Real.toNNReal_of_nonpos hv
    rw [h0] at hsg
    have hae := ae_zero_of_subgaussian_zero μ _ hsg (hXi.sub (integrable_const _))
      (by rw [integral_sub hXi (integrable_const _), hmean]; simp)
    rw [hs0]
    simp only [mul_zero, sub_zero, zero_div, zero_mul]
    rw [integral_eq_zero_of_ae]
    filter_upwards [hae] with ω hω
    simp only [Pi.zero_apply] at hω ⊢
    rw [hω]; simp

theorem le_maxArm [NeZero K] (f : Fin K → ℝ) (a : Fin K) : f a ≤ maxArm f :=
  Finset.le_sup' f (Finset.mem_univ a)

theorem maxArm_le [NeZero K] (f : Fin K → ℝ) (c : ℝ) (h : ∀ a, f a ≤ c) : maxArm f ≤ c :=
  Finset.sup'_le _ _ fun a _ => h a

theorem exists_maxArm_eq [NeZero K] (f : Fin K → ℝ) : ∃ a, maxArm f = f a := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨a, ha⟩

theorem maxArm_sub_le [NeZero K] (f g : Fin K → ℝ) :
    maxArm f - maxArm g ≤ maxArm (fun a => f a - g a) := by
  obtain ⟨a, ha⟩ := exists_maxArm_eq f
  rw [ha]
  have h1 := le_maxArm g a
  have h2 := le_maxArm (fun a => f a - g a) a
  linarith

theorem abs_maxArm_le [NeZero K] (f : Fin K → ℝ) : |maxArm f| ≤ ∑ a, |f a| := by
  obtain ⟨a, ha⟩ := exists_maxArm_eq f
  rw [ha]
  exact Finset.single_le_sum (f := fun a => |f a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)

theorem integrable_maxArm_of [NeZero K] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Fin K → Ω → ℝ) (hm : ∀ a, Measurable (f a)) (hi : ∀ a, Integrable (f a) μ) :
    Integrable (fun ω => maxArm (fun a => f a ω)) μ := by
  refine Integrable.mono' (g := fun ω => ∑ a, |f a ω|)
    (integrable_finset_sum Finset.univ fun a _ => (hi a).abs)
    (measurable_maxArm.comp (measurable_pi_lambda _ hm)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs]
  simpa using abs_maxArm_le (fun a => f a ω)

theorem le_sqrt_of_forall_pos (E A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → E ≤ A / l + l * B / 2) : E ≤ Real.sqrt (2 * A * B) := by
  by_cases hAB : 0 < A * B
  · have hA' : 0 < A := by
      rcases hA.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hAB; simp at hAB
    have hB' : 0 < B := by
      rcases hB.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hAB; simp at hAB
    set l := Real.sqrt (2 * A / B)
    have hl : 0 < l := Real.sqrt_pos.mpr (by positivity)
    have hl2 : l ^ 2 = 2 * A / B := Real.sq_sqrt (by positivity)
    have h1 := h l hl
    have hs : Real.sqrt (2 * A * B) = l * B := by
      rw [show 2 * A * B = (l * B) ^ 2 by rw [mul_pow, hl2]; field_simp]
      exact Real.sqrt_sq (by positivity)
    rw [hs]
    have : A / l = l * B / 2 := by
      rw [div_eq_iff hl.ne']
      have : l * B / 2 * l = l ^ 2 * B / 2 := by ring
      rw [this, hl2]; field_simp
    linarith
  · have hAB0 : A * B = 0 := le_antisymm (not_lt.mp hAB) (mul_nonneg hA hB)
    rw [show 2 * A * B = 2 * (A * B) by ring, hAB0, mul_zero, Real.sqrt_zero]
    by_contra hE
    push Not at hE
    rcases mul_eq_zero.mp hAB0 with h0 | h0
    · have := h (E / (B + 1)) (by positivity)
      rw [h0, zero_div, zero_add] at this
      have h2 : E / (B + 1) * B / 2 < E := by
        rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    · have := h (2 * A / E + 1) (by positivity)
      rw [h0, mul_zero, zero_div, add_zero] at this
      have h2 : A / (2 * A / E + 1) < E := by
        rw [div_lt_iff₀ (by positivity)]
        have : E * (2 * A / E + 1) = 2 * A + E := by field_simp
        rw [this]; linarith
      linarith

/-- Expected maximum of `K` variables with sub-Gaussian-type mgf bounds. -/
theorem max_mgf_bound [NeZero K] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Fin K → Ω → ℝ) (hm : ∀ a, Measurable (X a))
    (hi : ∀ a, Integrable (X a) μ) (v : ℝ) (hv : 0 ≤ v)
    (hmgf : ∀ a t, Integrable (fun ω => Real.exp (t * X a ω)) μ ∧
      ∫ ω, Real.exp (t * X a ω) ∂μ ≤ Real.exp (v * t ^ 2 / 2)) :
    ∫ ω, maxArm (fun a => X a ω) ∂μ ≤ Real.sqrt (2 * Real.log K * v) := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
  apply le_sqrt_of_forall_pos _ _ _ hlog hv
  intro l hl
  set u := Real.log K + l ^ 2 * v / 2
  have hmi := integrable_maxArm_of μ X hm hi
  have hsumi : Integrable (fun ω => ∑ a, Real.exp (l * X a ω)) μ :=
    integrable_finset_sum _ fun a _ => (hmgf a l).1
  have hpt : ∀ ω, l * maxArm (fun a => X a ω) ≤
      u - 1 + Real.exp (-u) * ∑ a, Real.exp (l * X a ω) := by
    intro ω
    have h1 := Real.add_one_le_exp (l * maxArm (fun a => X a ω) - u)
    obtain ⟨a, ha⟩ := exists_maxArm_eq (fun a => X a ω)
    have h2 : Real.exp (l * maxArm (fun a => X a ω)) ≤ ∑ a, Real.exp (l * X a ω) := by
      rw [ha]
      exact Finset.single_le_sum (f := fun a => Real.exp (l * X a ω))
        (fun a _ => (Real.exp_pos _).le) (Finset.mem_univ a)
    have h3 : Real.exp (l * maxArm (fun a => X a ω) - u) =
        Real.exp (-u) * Real.exp (l * maxArm (fun a => X a ω)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3] at h1
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-u)).le
    linarith
  have hRi : Integrable (fun ω => u - 1 + Real.exp (-u) * ∑ a, Real.exp (l * X a ω)) μ :=
    (integrable_const (u - 1)).add (hsumi.const_mul (Real.exp (-u)))
  have hint := integral_mono (hmi.const_mul l) hRi hpt
  rw [integral_const_mul, integral_add (integrable_const _) (hsumi.const_mul _),
    integral_const_mul, integral_finset_sum _ fun a _ => (hmgf a l).1] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  have hsum : ∑ a, ∫ ω, Real.exp (l * X a ω) ∂μ ≤ K * Real.exp (v * l ^ 2 / 2) := by
    calc ∑ a, ∫ ω, Real.exp (l * X a ω) ∂μ ≤ ∑ _a : Fin K, Real.exp (v * l ^ 2 / 2) :=
          Finset.sum_le_sum fun a _ => (hmgf a l).2
      _ = K * Real.exp (v * l ^ 2 / 2) := by simp
  have hcancel : Real.exp (-u) * (K * Real.exp (v * l ^ 2 / 2)) = 1 := by
    rw [show -u = -Real.log K + -(l ^ 2 * v / 2) by ring, Real.exp_add, Real.exp_neg,
      Real.exp_log (by linarith), Real.exp_neg]
    rw [show v * l ^ 2 / 2 = l ^ 2 * v / 2 by ring]
    field_simp
  have h4 := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-u)).le
  rw [hcancel] at h4
  have hu : u = Real.log K + l ^ 2 * v / 2 := rfl
  have h5 : l * ∫ ω, maxArm (fun a => X a ω) ∂μ ≤ Real.log K + l ^ 2 * v / 2 := by linarith
  have : (Real.log K / l + l * v / 2) = (Real.log K + l ^ 2 * v / 2) / l := by
    field_simp
  rw [this, le_div_iff₀ hl]
  linarith

theorem armLaw_map_fst (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) :
    (armLaw M a yb).map Prod.fst = prior M a yb := by
  haveI : ∀ θ, IsProbabilityMeasure (rewSeq M a θ) := rewSeq_isProb M hnorm a
  ext s hs
  rw [Measure.map_apply measurable_fst hs, armLaw_apply M hnorm a hA yb _ (measurable_fst hs)]
  have : ∀ θ, rewSeq M a θ (Prod.mk θ ⁻¹' (Prod.fst ⁻¹' s)) = s.indicator 1 θ := by
    intro θ
    by_cases h : θ ∈ s
    · have : Prod.mk θ ⁻¹' (Prod.fst ⁻¹' s) = (Set.univ : Set (ℕ → ℝ)) := by
        ext r; simp [h]
      rw [this, Set.indicator_of_mem h]; simp
    · have : Prod.mk θ ⁻¹' (Prod.fst ⁻¹' s) = (∅ : Set (ℕ → ℝ)) := by
        ext r; simp [h]
      rw [this, Set.indicator_of_notMem h]; simp
  simp_rw [this]
  rw [lintegral_indicator_one hs]

theorem I_map_theta (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) :
    (I M y).map (fun ω b => (ω b).1) = priorLaw M y := by
  have hA : ∀ b, Measurable (M.A b) := fun b => (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A b) from (hsmooth b).1)).1.continuous.measurable
  haveI := fun b => armLaw_isProb M L hnorm hsmooth b (y b) (hall b)
  unfold I priorLaw
  rw [Measure.infinitePi_map_pi _ (fun b => measurable_fst)]
  congr 1
  funext b
  exact armLaw_map_fst M hnorm b (hA b) (y b)

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem measurable_muHat (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (a : Fin K) (n : ℕ) : Measurable (fun ω => muHat M y a n ω) := by
  unfold muHat
  exact (measurable_muBar M L hnorm hsmooth a).comp (by fun_prop)

theorem integrable_mu_I (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) :
    Integrable (fun ω : Outcome K => mu M a (ω a).1) (I M y) := by
  have hA : Measurable (M.A a) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A a) from (hsmooth a).1)).1.continuous.measurable
  have hmi := (lemma_5_mu M L hnorm hsmooth a (y a) (hall a)).2.1
  rw [← armLaw_map_fst M hnorm a hA (y a)] at hmi
  exact integrable_I_eval M L hnorm hsmooth y hall a (fun x => mu M a x.1)
    (hmi.comp_measurable measurable_fst)

theorem integral_comp_sel' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → Fin K) (hA : Measurable A) (f : Fin K → ℝ) :
    ∫ θ, f (A θ) ∂P = ∑ a, ((P.map A) {a}).toReal * f a := by
  rw [← integral_map hA.aemeasurable (by fun_prop)]
  haveI : IsProbabilityMeasure (P.map A) := Measure.isProbabilityMeasure_map hA.aemeasurable
  rw [integral_fintype (Integrable.of_finite)]
  rfl

/-- Per-step bound for IRS.FH at a proper belief with remaining horizon `n + 1`. -/
theorem fh_step [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (sel : (Fin K → ℝ) → Fin K) (hsel : IsArgmaxSel sel)
    (hsel_meas : Measurable sel) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (ν : ℝ) (hν : 0 < ν) (hνy : ∀ b, ν ≤ (y b).2) (c : ℝ) (hc : 0 < c) (n : ℕ) :
    (∑ a, (fhPol M sel (n + 1) y {a}).toReal = 1) ∧
    mT M y - ∑ a, (fhPol M sel (n + 1) y {a}).toReal * muBar M a (y a) ≤
      Real.sqrt (2 * Real.log K * (max L 0 / (ν + n))) +
      ∑ b, Real.sqrt (L * n / ((y b).2 * ((y b).2 + n))) / c * Real.exp (-c ^ 2 / 2) +
      c * ∑ a, (fhPol M sel (n + 1) y {a}).toReal *
        Real.sqrt (L * n / ((y a).2 * ((y a).2 + n))) := by
  haveI := I_isProb M L hnorm hsmooth y hall
  set mh : Fin K → Outcome K → ℝ := fun a ω => muHat M y a n ω with hmh
  have hmhm : ∀ a, Measurable (mh a) := fun a => measurable_muHat M L hnorm hsmooth y a n
  set B : Outcome K → Fin K := fun ω => sel (fun a => mh a ω) with hB
  have hBm : Measurable B := hsel_meas.comp (measurable_pi_lambda _ fun a => hmhm a)
  have hfh : fhPol M sel (n + 1) y = (I M y).map B := by
    show (I M y).map (fun ω => sel fun a => muHat M y a (n + 1 - 1) ω) = _
    simp only [Nat.add_sub_cancel]; rfl
  have key := integral_comp_sel' (I M y) B hBm
  rw [hfh]
  refine ⟨?_, ?_⟩
  · have := key (fun _ => 1)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    exact this.symm
  set σ : Fin K → ℝ := fun b => Real.sqrt (L * n / ((y b).2 * ((y b).2 + n))) with hσ
  have hμbar := key (fun a => muBar M a (y a))
  have hσs := key σ
  rw [← hμbar, ← hσs]
  -- the θ-part
  have hmui : ∀ a, Integrable (fun ω : Outcome K => mu M a (ω a).1) (I M y) :=
    integrable_mu_I M L hnorm hsmooth y hall
  have hmum : ∀ a, Measurable (fun ω : Outcome K => mu M a (ω a).1) := fun a =>
    (measurable_mu M L hnorm hsmooth a).comp (measurable_fst.comp (measurable_pi_apply a))
  have hmhi : ∀ a, Integrable (mh a) (I M y) := fun a => (hat_subG_I M L hnorm hsmooth y hall a n).1
  have hmT : mT M y = ∫ ω, maxArm (fun b => mu M b (ω b).1) ∂(I M y) := by
    unfold mT
    have hgm : Measurable (fun θ : Fin K → ℝ => maxArm (fun b => mu M b (θ b))) :=
      measurable_maxArm.comp (measurable_pi_lambda _ fun b =>
        (measurable_mu M L hnorm hsmooth b).comp (measurable_pi_apply b))
    have hpm : Measurable (fun (ω : Outcome K) (b : Fin K) => (ω b).1) :=
      measurable_pi_lambda _ fun b => measurable_fst.comp (measurable_pi_apply b)
    rw [← I_map_theta M L hnorm hsmooth y hall, integral_map hpm.aemeasurable
      hgm.aestronglyMeasurable]
  rw [hmT]
  have hmax1 := integrable_maxArm_of (I M y) _ hmum hmui
  have hmax2 := integrable_maxArm_of (I M y) mh hmhm hmhi
  -- Term 1
  set v := max L 0 / (ν + n) with hv
  have hv0 : 0 ≤ v := div_nonneg (le_max_right _ _) (by positivity)
  have hT1 : ∫ ω, maxArm (fun b => mu M b (ω b).1) ∂(I M y) - ∫ ω, maxArm (fun b => mh b ω) ∂(I M y)
      ≤ Real.sqrt (2 * Real.log K * v) := by
    rw [← integral_sub hmax1 hmax2]
    refine (integral_mono (hmax1.sub hmax2)
      (integrable_maxArm_of (I M y) (fun b ω => mu M b (ω b).1 - mh b ω)
        (fun b => (hmum b).sub (hmhm b)) fun b => (hmui b).sub (hmhi b))
      fun ω => maxArm_sub_le _ _).trans ?_
    refine max_mgf_bound (I M y) (fun b ω => mu M b (ω b).1 - mh b ω)
      (fun b => (hmum b).sub (hmhm b)) (fun b => (hmui b).sub (hmhi b)) v hv0 fun b t => ?_
    obtain ⟨h1, h2⟩ := gap_mgf_I M L hnorm hsmooth y hall b n t
    refine ⟨h1, h2.trans (Real.exp_le_exp.mpr ?_)⟩
    have hyb := hνy b
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hyp : 0 < (y b).2 + n := by linarith
    have h3 : L / ((y b).2 + n) ≤ v := by
      calc L / ((y b).2 + n) ≤ max L 0 / ((y b).2 + n) :=
            div_le_div_of_nonneg_right (le_max_left _ _) hyp.le
        _ ≤ v := div_le_div_of_nonneg_left (le_max_right _ _) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg t)
    linarith
  -- Term 2
  set err : Fin K → Outcome K → ℝ := fun b ω => max (mh b ω - muBar M b (y b) - c * σ b) 0
    with herr
  have herrb : ∀ b, Integrable (err b) (I M y) ∧
      ∫ ω, err b ω ∂(I M y) ≤ σ b / c * Real.exp (-c ^ 2 / 2) := by
    intro b
    obtain ⟨hi, hmean, hsg⟩ := hat_subG_I M L hnorm hsmooth y hall b n
    exact tail_subG (I M y) (mh b) (muBar M b (y b)) _ hi hmean hsg c hc
  have hbi : Integrable (fun ω => muBar M (B ω) (y (B ω))) (I M y) :=
    (Integrable.of_finite (μ := (I M y).map B) (f := fun a => muBar M a (y a))).comp_measurable hBm
  have hσi : Integrable (fun ω => c * σ (B ω)) (I M y) :=
    ((Integrable.of_finite (μ := (I M y).map B) (f := σ)).comp_measurable hBm).const_mul c
  have hsumi : Integrable (fun ω => ∑ b, err b ω) (I M y) :=
    integrable_finset_sum _ fun b _ => (herrb b).1
  have hT2 : ∫ ω, maxArm (fun b => mh b ω) ∂(I M y) - ∫ ω, muBar M (B ω) (y (B ω)) ∂(I M y) ≤
      ∑ b, σ b / c * Real.exp (-c ^ 2 / 2) + c * ∫ ω, σ (B ω) ∂(I M y) := by
    rw [← integral_sub hmax2 hbi, ← integral_const_mul]
    calc ∫ ω, (maxArm (fun b => mh b ω) - muBar M (B ω) (y (B ω))) ∂(I M y)
        ≤ ∫ ω, ((∑ b, err b ω) + c * σ (B ω)) ∂(I M y) := by
          refine integral_mono (hmax2.sub hbi) (hsumi.add hσi) fun ω => ?_
          simp only
          rw [maxArm_eq_sel sel hsel]
          have h1 : mh (B ω) ω - muBar M (B ω) (y (B ω)) ≤ err (B ω) ω + c * σ (B ω) := by
            simp only [herr]
            have := le_max_left (mh (B ω) ω - muBar M (B ω) (y (B ω)) - c * σ (B ω)) 0
            linarith
          have h2 : err (B ω) ω ≤ ∑ b, err b ω :=
            Finset.single_le_sum (f := fun b => err b ω) (fun b _ => le_max_right _ _)
              (Finset.mem_univ _)
          show mh (B ω) ω - muBar M (B ω) (y (B ω)) ≤ _
          linarith
      _ = ∑ b, ∫ ω, err b ω ∂(I M y) + ∫ ω, c * σ (B ω) ∂(I M y) := by
          rw [integral_add hsumi hσi, integral_finset_sum _ fun b _ => (herrb b).1]
      _ ≤ ∑ b, σ b / c * Real.exp (-c ^ 2 / 2) + ∫ ω, c * σ (B ω) ∂(I M y) := by
          gcongr with b
          exact (herrb b).2
  linarith

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem armLaw_eq_comp (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) :
    armLaw M a yb = (armK M hnorm a hA ∘ₖ priorK M a hA) yb := by
  rw [Kernel.comp_apply]
  unfold armLaw
  congr 1
  funext θ
  exact (armK_apply M hnorm a hA θ).symm

theorem measurable_armLaw (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) : Measurable (fun yb => armLaw M a yb) := by
  have : (fun yb => armLaw M a yb) = fun yb => (armK M hnorm a hA ∘ₖ priorK M a hA) yb := by
    funext yb; exact armLaw_eq_comp M hnorm a hA yb
  rw [this]; exact Kernel.measurable _

theorem armLaw_univ_le (M : NEFModel K) (hnorm : IsNormalized M) (a : Fin K)
    (hA : Measurable (M.A a)) (yb : ℝ × ℝ) : armLaw M a yb Set.univ ≤ 1 := by
  haveI : ∀ θ, IsProbabilityMeasure (rewSeq M a θ) := rewSeq_isProb M hnorm a
  rw [armLaw_apply M hnorm a hA yb _ MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, lintegral_const, one_mul]
  exact prior_univ_le_one M a yb

theorem I_apply_eq (M : NEFModel K) (y : Fin K → ℝ × ℝ) (S : Set (Outcome K)) :
    I M y S = if ∀ b, armLaw M b (y b) Set.univ = 1 then
      Measure.pi (fun b => armLaw M b (y b)) S else 0 := by
  by_cases h : ∀ b, armLaw M b (y b) Set.univ = 1
  · have hp : ∀ b, IsProbabilityMeasure (armLaw M b (y b)) := fun b => ⟨h b⟩
    rw [if_pos h]
    unfold I
    rw [Measure.infinitePi_eq_pi]
  · rw [if_neg h]
    have hp : ¬ ∀ b, IsProbabilityMeasure (armLaw M b (y b)) := fun h' => h fun b => (h' b).measure_univ
    unfold I Measure.infinitePi
    rw [dif_neg hp]; rfl

theorem measurable_pi_armLaw (M : NEFModel K) (hnorm : IsNormalized M)
    (hA : ∀ b, Measurable (M.A b)) :
    Measurable (fun y : Fin K → ℝ × ℝ => Measure.pi (fun b => armLaw M b (y b))) := by
  haveI : ∀ (b : Fin K) (yb : ℝ × ℝ), IsFiniteMeasure (armLaw M b yb) :=
    fun b yb => ⟨lt_of_le_of_lt (armLaw_univ_le M hnorm b (hA b) yb) ENNReal.one_lt_top⟩
  refine Measurable.measure_of_isPiSystem (S := Set.pi Set.univ '' Set.pi Set.univ
      fun _ => {s : Set (ℝ × (ℕ → ℝ)) | MeasurableSet s}) generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_setOf_eq, true_implies] at ht
    simp_rw [Measure.pi_pi]
    refine Finset.measurable_prod _ fun b _ => ?_
    exact (Measure.measurable_coe (ht b)).comp ((measurable_armLaw M hnorm b (hA b)).comp
      (measurable_pi_apply b))
  · have : (fun y : Fin K → ℝ × ℝ => Measure.pi (fun b => armLaw M b (y b)) Set.univ) =
        fun y => ∏ b, armLaw M b (y b) Set.univ := by
      funext y; rw [← Set.pi_univ, Measure.pi_pi]
    rw [this]
    refine Finset.measurable_prod _ fun b _ => ?_
    exact (Measure.measurable_coe MeasurableSet.univ).comp
      ((measurable_armLaw M hnorm b (hA b)).comp (measurable_pi_apply b))

theorem measurable_I (M : NEFModel K) (hnorm : IsNormalized M) (hA : ∀ b, Measurable (M.A b)) :
    Measurable (fun y => I M y) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp_rw [I_apply_eq]
  refine Measurable.ite ?_ ((Measure.measurable_coe hS).comp (measurable_pi_armLaw M hnorm hA))
    measurable_const
  have : {y : Fin K → ℝ × ℝ | ∀ b, armLaw M b (y b) Set.univ = 1} =
      ⋂ b, (fun y : Fin K → ℝ × ℝ => armLaw M b (y b) Set.univ) ⁻¹' {1} := by
    ext y; simp
  rw [this]
  exact MeasurableSet.iInter fun b => ((Measure.measurable_coe MeasurableSet.univ).comp
    ((measurable_armLaw M hnorm b (hA b)).comp (measurable_pi_apply b))) (measurableSet_singleton 1)

theorem I_univ_le (M : NEFModel K) (y : Fin K → ℝ × ℝ) : I M y Set.univ ≤ 1 := by
  rw [I_apply_eq]
  split_ifs with h
  · haveI : ∀ b, IsProbabilityMeasure (armLaw M b (y b)) := fun b => ⟨h b⟩
    simp
  · exact zero_le_one

/-- The outcome law as a kernel of the belief. -/
noncomputable def IK (M : NEFModel K) (hnorm : IsNormalized M) (hA : ∀ b, Measurable (M.A b)) :
    Kernel (Fin K → ℝ × ℝ) (Outcome K) := ⟨fun y => I M y, measurable_I M hnorm hA⟩

instance (M : NEFModel K) (hnorm : IsNormalized M) (hA : ∀ b, Measurable (M.A b)) :
    IsFiniteKernel (IK M hnorm hA) :=
  ⟨⟨1, ENNReal.one_lt_top, fun y => I_univ_le M y⟩⟩

theorem measurable_fhPol (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (sel : (Fin K → ℝ) → Fin K) (hsel_meas : Measurable sel) (n : ℕ) (a : Fin K) :
    Measurable (fun y => (fhPol M sel n y {a}).toReal) := by
  have hA : ∀ b, Measurable (M.A b) := fun b => (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A b) from (hsmooth b).1)).1.continuous.measurable
  have hjoint : Measurable (fun p : (Fin K → ℝ × ℝ) × Outcome K =>
      sel (fun b => muHat M p.1 b (n - 1) p.2)) := by
    refine hsel_meas.comp (measurable_pi_lambda _ fun b => ?_)
    unfold muHat
    exact (measurable_muBar M L hnorm hsmooth b).comp (by fun_prop)
  set t : Set ((Fin K → ℝ × ℝ) × Outcome K) :=
    {p | sel (fun b => muHat M p.1 b (n - 1) p.2) = a} with htdef
  have ht : MeasurableSet t := hjoint (measurableSet_singleton a)
  have hk := Kernel.measurable_kernel_prodMk_left (κ := IK M hnorm hA) ht
  have e : ∀ y, fhPol M sel n y {a} = IK M hnorm hA y (Prod.mk y ⁻¹' t) := by
    intro y
    have hBm : Measurable (fun ω => sel (fun b => muHat M y b (n - 1) ω)) :=
      hsel_meas.comp (measurable_pi_lambda _ fun b => measurable_muHat M L hnorm hsmooth y b (n - 1))
    have h1 : fhPol M sel n y = (I M y).map (fun ω => sel (fun b => muHat M y b (n - 1) ω)) := rfl
    have h2 : IK M hnorm hA y = I M y := rfl
    rw [h1, h2, Measure.map_apply hBm (measurableSet_singleton a)]
    congr 1
  simp_rw [e]
  exact hk.ennreal_toReal

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory Filter Topology
namespace InfoRelaxTS.Gap

variable {K : ℕ}

/-- First Borel–Cantelli with geometric tail bounds. -/
theorem ae_eventually_lt_of_geom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : ℕ → Ω → ℝ) (ε C r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ n, μ.real {ω | ε ≤ |f n ω|} ≤ C * r ^ n) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |f n ω| < ε := by
  have hs : (∑' n, μ {ω | ε ≤ |f n ω|}) ≠ ⊤ := by
    have hle : ∀ n, μ {ω | ε ≤ |f n ω|} ≤ ENNReal.ofReal (C * r ^ n) := by
      intro n
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hb n)
    have hC : 0 ≤ C := by
      have := hb 0
      simp only [pow_zero, mul_one] at this
      exact le_trans measureReal_nonneg this
    have hsum : Summable (fun n => C * r ^ n) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left C
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω] with n hn
  simpa using hn

/-- The gap `μ_a(θ_a) − μ̂_{a,n}` is sub-Gaussian with variance proxy `L'/(ν_a + n)`, `L' = max L 1`. -/
theorem gap_subG (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) (n : ℕ) :
    HasSubgaussianMGF (fun ω => mu M a (ω a).1 - muHat M y a n ω)
      ⟨max L 1 / ((y a).2 + n), by have := (hall a).1; positivity⟩ (I M y) ∧
    HasSubgaussianMGF (fun ω => -(mu M a (ω a).1 - muHat M y a n ω))
      ⟨max L 1 / ((y a).2 + n), by have := (hall a).1; positivity⟩ (I M y) := by
  have hν : 0 < (y a).2 + n := by have := (hall a).1; positivity
  have key : ∀ t : ℝ, Real.exp (L / ((y a).2 + n) * t ^ 2 / 2) ≤
      Real.exp (max L 1 / ((y a).2 + n) * t ^ 2 / 2) := by
    intro t
    apply Real.exp_le_exp.mpr
    have : L / ((y a).2 + n) ≤ max L 1 / ((y a).2 + n) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hν.le
    have ht : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  constructor
  · refine ⟨fun t => (gap_mgf_I M L hnorm hsmooth y hall a n t).1, fun t => ?_⟩
    simp only [mgf, NNReal.coe_mk]
    exact (gap_mgf_I M L hnorm hsmooth y hall a n t).2.trans (key t)
  · refine ⟨fun t => ?_, fun t => ?_⟩
    · have := (gap_mgf_I M L hnorm hsmooth y hall a n (-t)).1
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only; ring_nf
    · simp only [mgf, NNReal.coe_mk]
      have h := (gap_mgf_I M L hnorm hsmooth y hall a n (-t)).2
      have e : ∫ ω, Real.exp (t * -(mu M a (ω a).1 - muHat M y a n ω)) ∂(I M y) =
          ∫ ω, Real.exp (-t * (mu M a (ω a).1 - muHat M y a n ω)) ∂(I M y) := by
        congr 1; funext ω; ring_nf
      rw [e]
      refine h.trans ?_
      have := key t
      rwa [show (-t) ^ 2 = t ^ 2 by ring]

/-- Proposition 5: `μ̂_{a,n} → μ_a(θ_a)` almost surely under `ℐ(y)`. -/
theorem muHat_tendsto (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) :
    ∀ᵐ ω ∂(I M y), Tendsto (fun n => muHat M y a n ω) atTop (𝓝 (mu M a (ω a).1)) := by
  haveI := I_isProb M L hnorm hsmooth y hall
  have hν : 0 < (y a).2 := (hall a).1
  set L' := max L 1 with hL'
  have hL'0 : 0 < L' := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- for every `ε = 1/(k+1)`, eventually `|μ - μ̂_n| < ε`
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂(I M y), ∀ᶠ n in atTop,
      |mu M a (ω a).1 - muHat M y a n ω| < 1 / (k + 1) := by
    intro k
    set ε : ℝ := 1 / (k + 1) with hε
    have hε0 : 0 < ε := by positivity
    set r : ℝ := Real.exp (-ε ^ 2 / (2 * L')) with hr
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := by
      rw [hr, Real.exp_lt_one_iff]
      have : 0 < ε ^ 2 / (2 * L') := by positivity
      rw [neg_div]; linarith
    refine ae_eventually_lt_of_geom (I M y) _ ε (2 * Real.exp (-ε ^ 2 * (y a).2 / (2 * L'))) r hr0
      hr1 fun n => ?_
    obtain ⟨h1, h2⟩ := gap_subG M L hnorm hsmooth y hall a n
    have b1 : (I M y).real {ω | ε ≤ mu M a (ω a).1 - muHat M y a n ω} ≤
        Real.exp (-ε ^ 2 / (2 * (L' / ((y a).2 + n)))) := h1.measure_ge_le hε0.le
    have b2 : (I M y).real {ω | ε ≤ -(mu M a (ω a).1 - muHat M y a n ω)} ≤
        Real.exp (-ε ^ 2 / (2 * (L' / ((y a).2 + n)))) := h2.measure_ge_le hε0.le
    have hsub : {ω | ε ≤ |mu M a (ω a).1 - muHat M y a n ω|} ⊆
        {ω | ε ≤ mu M a (ω a).1 - muHat M y a n ω} ∪
          {ω | ε ≤ -(mu M a (ω a).1 - muHat M y a n ω)} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω
      rcases le_abs'.mp hω with h | h
      · right; simp only [Set.mem_setOf_eq]; linarith
      · left; exact h
    have hexp : Real.exp (-ε ^ 2 / (2 * (L' / ((y a).2 + n)))) =
        Real.exp (-ε ^ 2 * (y a).2 / (2 * L')) * r ^ n := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      field_simp
      ring
    calc (I M y).real {ω | ε ≤ |mu M a (ω a).1 - muHat M y a n ω|}
        ≤ (I M y).real ({ω | ε ≤ mu M a (ω a).1 - muHat M y a n ω} ∪
          {ω | ε ≤ -(mu M a (ω a).1 - muHat M y a n ω)}) := measureReal_mono hsub
      _ ≤ (I M y).real {ω | ε ≤ mu M a (ω a).1 - muHat M y a n ω} +
          (I M y).real {ω | ε ≤ -(mu M a (ω a).1 - muHat M y a n ω)} := measureReal_union_le _ _
      _ ≤ _ := by rw [hexp] at b1 b2; linarith
  rw [← ae_all_iff] at hk
  filter_upwards [hk] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := (hω k).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact (hN n hn).trans hk

/-- A selector of the argmax picks the strict maximizer of the limit eventually. -/
theorem sel_eventually [NeZero K] (sel : (Fin K → ℝ) → Fin K) (hsel : IsArgmaxSel sel)
    (v : ℕ → Fin K → ℝ) (w : Fin K → ℝ) (hv : ∀ c, Tendsto (fun n => v n c) atTop (𝓝 (w c)))
    (hw : ∀ i j, i ≠ j → w i ≠ w j) : ∀ᶠ n in atTop, sel (v n) = sel w := by
  set b := sel w
  have hstrict : ∀ c, c ≠ b → w c < w b := fun c hc =>
    lt_of_le_of_ne (hsel w c) (hw c b hc)
  have hev : ∀ c, ∀ᶠ n in atTop, c ≠ b → v n c < v n b := by
    intro c
    by_cases hc : c = b
    · exact Eventually.of_forall fun n h => absurd hc h
    · have ht : Tendsto (fun n => v n b - v n c) atTop (𝓝 (w b - w c)) := (hv b).sub (hv c)
      have := ht.eventually (lt_mem_nhds (show (0 : ℝ) < w b - w c by linarith [hstrict c hc]))
      filter_upwards [this] with n hn _
      linarith
  filter_upwards [eventually_all.mpr hev] with n hn
  by_contra h
  have h1 := hn (sel (v n)) h
  have h2 := hsel (v n) b
  linarith

/-- Proposition 1 (55): the action distribution of IRS.FH converges to that of Thompson sampling
as the horizon grows, provided the mean rewards of distinct arms differ almost surely. -/
theorem fh_action_tendsto [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (sel : (Fin K → ℝ) → Fin K) (hsel : IsArgmaxSel sel)
    (hsel_meas : Measurable sel) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (hties : ∀ᵐ θ ∂(priorLaw M y), ∀ i j, i ≠ j → mu M i (θ i) ≠ mu M j (θ j)) (a : Fin K) :
    Tendsto (fun T => (fhPol M sel T y {a}).toReal) atTop
      (𝓝 ((tsPol M sel 1 y {a}).toReal)) := by
  haveI := I_isProb M L hnorm hsmooth y hall
  have hθm : Measurable (fun ω : Outcome K => fun b => (ω b).1) :=
    measurable_pi_lambda _ fun b => measurable_fst.comp (measurable_pi_apply b)
  have hmuθ : Measurable (fun θ : Fin K → ℝ => sel fun b => mu M b (θ b)) :=
    hsel_meas.comp (measurable_pi_lambda _ fun b =>
      (measurable_mu M L hnorm hsmooth b).comp (measurable_pi_apply b))
  set A : Outcome K → Fin K := fun ω => sel fun b => mu M b (ω b).1 with hA
  have hAm : Measurable A := hmuθ.comp hθm
  set AT : ℕ → Outcome K → Fin K := fun T ω => sel fun b => muHat M y b (T - 1) ω with hAT
  have hATm : ∀ T, Measurable (AT T) := fun T =>
    hsel_meas.comp (measurable_pi_lambda _ fun b => measurable_muHat M L hnorm hsmooth y b (T - 1))
  have hS : MeasurableSet {ω | A ω = a} := hAm (measurableSet_singleton a)
  have hST : ∀ T, MeasurableSet {ω | AT T ω = a} := fun T => hATm T (measurableSet_singleton a)
  -- both sides as integrals of indicators
  have hlhs : ∀ T, (fhPol M sel T y {a}).toReal = ∫ ω, {ω | AT T ω = a}.indicator 1 ω ∂(I M y) := by
    intro T
    rw [integral_indicator_one (hST T)]
    have : fhPol M sel T y = (I M y).map (AT T) := rfl
    rw [this, Measure.map_apply (hATm T) (measurableSet_singleton a)]
    rfl
  have hrhs : (tsPol M sel 1 y {a}).toReal = ∫ ω, {ω | A ω = a}.indicator 1 ω ∂(I M y) := by
    rw [integral_indicator_one hS]
    have : tsPol M sel 1 y = (priorLaw M y).map (fun θ => sel fun b => mu M b (θ b)) := rfl
    rw [this, Measure.map_apply hmuθ (measurableSet_singleton a),
      ← I_map_theta M L hnorm hsmooth y hall, Measure.map_apply hθm (hmuθ (measurableSet_singleton a))]
    rfl
  simp_rw [hlhs]
  rw [hrhs]
  -- dominated convergence
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun T => (measurable_const.indicator (hST T)).aestronglyMeasurable) (integrable_const 1)
    (fun T => Eventually.of_forall fun ω => ?_) ?_
  · simp only [Set.indicator, Pi.one_apply]
    split_ifs <;> simp
  · have hconv : ∀ b, ∀ᵐ ω ∂(I M y), Tendsto (fun n => muHat M y b n ω) atTop (𝓝 (mu M b (ω b).1)) :=
      fun b => muHat_tendsto M L hnorm hsmooth y hall b
    rw [← ae_all_iff] at hconv
    have hties' : ∀ᵐ ω ∂(I M y), ∀ i j, i ≠ j → mu M i (ω i).1 ≠ mu M j (ω j).1 := by
      rw [← I_map_theta M L hnorm hsmooth y hall] at hties
      exact ae_of_ae_map hθm.aemeasurable hties
    filter_upwards [hconv, hties'] with ω hω hn
    have hv : ∀ c, Tendsto (fun T => muHat M y c (T - 1) ω) atTop (𝓝 (mu M c (ω c).1)) :=
      fun c => (hω c).comp (tendsto_sub_atTop_nat 1)
    have hev := sel_eventually sel hsel (fun T c => muHat M y c (T - 1) ω)
      (fun c => mu M c (ω c).1) hv hn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with T hT
    simp only [Set.indicator, Set.mem_ofPred_eq, hAT, hA]
    rw [hT]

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

/-- The arms other than `a`. -/
def restSet (a : Fin K) : Finset (Fin K) := Finset.univ.erase a

/-- Coordinates of an outcome other than arm `a`. -/
def restOf (a : Fin K) (ω : Outcome K) : restSet a → ℝ × (ℕ → ℝ) := fun i => ω i

/-- Reassemble an outcome from arm `a`'s coordinate and the others. -/
def joinA (a : Fin K) (p : (ℝ × (ℕ → ℝ)) × (restSet a → ℝ × (ℕ → ℝ))) : Outcome K :=
  fun b => if h : b = a then p.1 else p.2 ⟨b, by simp [restSet, h]⟩

theorem joinA_restOf (a : Fin K) (ω : Outcome K) : joinA a (ω a, restOf a ω) = ω := by
  funext b
  by_cases h : b = a
  · subst h; simp [joinA]
  · simp [joinA, h, restOf]

theorem measurable_restOf (a : Fin K) : Measurable (restOf a) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i : Fin K)

theorem measurable_joinA (a : Fin K) : Measurable (joinA a) := by
  refine measurable_pi_lambda _ fun b => ?_
  by_cases h : b = a
  · have : (fun p : (ℝ × (ℕ → ℝ)) × (restSet a → ℝ × (ℕ → ℝ)) => joinA a p b) = fun p => p.1 := by
      funext p; simp [joinA, h]
    rw [this]; exact measurable_fst
  · have : (fun p : (ℝ × (ℕ → ℝ)) × (restSet a → ℝ × (ℕ → ℝ)) => joinA a p b) =
        fun p => p.2 ⟨b, by simp [restSet, h]⟩ := by
      funext p; simp [joinA, h]
    rw [this]; exact (measurable_pi_apply _).comp measurable_snd

/-- Law of the other arms. -/
noncomputable def restLaw (M : NEFModel K) (a : Fin K) (y : Fin K → ℝ × ℝ) :
    Measure (restSet a → ℝ × (ℕ → ℝ)) :=
  Measure.infinitePi fun i : restSet a => armLaw M i (y i)

theorem I_split (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) :
    (I M y).map (fun ω => (ω a, restOf a ω)) = (armLaw M a (y a)).prod (restLaw M a y) := by
  have : ∀ b, IsProbabilityMeasure (armLaw M b (y b)) := fun b =>
    armLaw_isProb M L hnorm hsmooth b (y b) (hall b)
  haveI := I_isProb M L hnorm hsmooth y hall
  have hind : iIndepFun (fun (i : Fin K) (ω : Outcome K) => ω i) (I M y) :=
    iIndepFun_infinitePi (X := fun i ω => ω) (fun i => measurable_id)
  have h1 := hind.indepFun_finset {a} (restSet a) (by simp [restSet])
    (fun i => measurable_pi_apply i)
  have h2 : IndepFun (fun ω : Outcome K => ω a) (restOf a) (I M y) := by
    have hφ : Measurable (fun v : ({a} : Finset (Fin K)) → ℝ × (ℕ → ℝ) => v ⟨a, by simp⟩) :=
      measurable_pi_apply _
    have hψ : Measurable (fun v : (restSet a) → ℝ × (ℕ → ℝ) => v) := measurable_id
    exact h1.comp hφ hψ
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
    (measurable_restOf a).aemeasurable).mp h2]
  congr 1
  · exact I_map_eval M L hnorm hsmooth y hall a
  · unfold restLaw I
    exact Measure.map_infinitePi_infinitePi_of_inj (f := (Subtype.val : restSet a → Fin K))
      Subtype.val_injective

theorem lintegral_I_split (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (a : Fin K) (F : Outcome K → ENNReal) (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(I M y) = ∫⁻ x, ∫⁻ v, F (joinA a (x, v)) ∂(restLaw M a y) ∂(armLaw M a (y a)) := by
  have : ∀ b, IsProbabilityMeasure (armLaw M b (y b)) := fun b =>
    armLaw_isProb M L hnorm hsmooth b (y b) (hall b)
  haveI : IsProbabilityMeasure (restLaw M a y) := by unfold restLaw; infer_instance
  have hm : Measurable (fun ω : Outcome K => (ω a, restOf a ω)) :=
    (measurable_pi_apply a).prodMk (measurable_restOf a)
  calc ∫⁻ ω, F ω ∂(I M y) = ∫⁻ ω, F (joinA a (ω a, restOf a ω)) ∂(I M y) := by
        simp only [joinA_restOf]
    _ = ∫⁻ p, F (joinA a p) ∂((I M y).map (fun ω => (ω a, restOf a ω))) :=
        (lintegral_map (hF.comp (measurable_joinA a)) hm).symm
    _ = _ := by
        rw [I_split M L hnorm hsmooth y hall a]
        exact lintegral_prod _ (hF.comp (measurable_joinA a)).aemeasurable

/-- Shift arm `a`'s reward sequence: prepend the reward `r`. -/
def shiftA (a : Fin K) (r : ℝ) (ω : Outcome K) : Outcome K :=
  Function.update ω a ((ω a).1, consR (r, (ω a).2))

theorem measurable_shiftA (a : Fin K) (r : ℝ) : Measurable (shiftA (K := K) a r) := by
  refine measurable_pi_lambda _ fun b => ?_
  by_cases h : b = a
  · subst h
    have : (fun ω : Outcome K => shiftA b r ω b) = fun ω => ((ω b).1, consR (r, (ω b).2)) := by
      funext ω; simp [shiftA]
    rw [this]
    exact (measurable_fst.comp (measurable_pi_apply b)).prodMk
      (measurable_consR.comp (measurable_const.prodMk (measurable_snd.comp (measurable_pi_apply b))))
  · have : (fun ω : Outcome K => shiftA a r ω b) = fun ω => ω b := by
      funext ω; simp [shiftA, Function.update_of_ne h]
    rw [this]; exact measurable_pi_apply b

theorem shiftA_joinA (a : Fin K) (r : ℝ) (x : ℝ × (ℕ → ℝ)) (v : restSet a → ℝ × (ℕ → ℝ)) :
    shiftA a r (joinA a (x, v)) = joinA a ((x.1, consR (r, x.2)), v) := by
  funext b
  by_cases h : b = a
  · subst h; simp [shiftA, joinA]
  · simp [shiftA, joinA, h]

theorem restLaw_update (M : NEFModel K) (a : Fin K) (y : Fin K → ℝ × ℝ) (yb : ℝ × ℝ) :
    restLaw M a (Function.update y a yb) = restLaw M a y := by
  unfold restLaw
  congr 1
  funext i
  have : (i : Fin K) ≠ a := by have := i.2; simp [restSet] at this; exact this
  rw [Function.update_of_ne this]

/-- Remark 9 (194), one step: after the first reward `r` of arm `a`, the remaining outcome has
law `ℐ(y)` with arm `a`'s belief updated to `𝒰(y_a, r)`. -/
theorem I_shift (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K)
    (F : Outcome K → ENNReal) (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(I M y) =
      ∫⁻ r, ∫⁻ ω, F (shiftA a r ω) ∂(I M (Function.update y a (U (y a) r)))
        ∂(predLaw M a (y a)) := by
  have hA : Measurable (M.A a) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A a) from (hsmooth a).1)).1.continuous.measurable
  have : ∀ b, IsProbabilityMeasure (armLaw M b (y b)) := fun b =>
    armLaw_isProb M L hnorm hsmooth b (y b) (hall b)
  haveI : IsProbabilityMeasure (restLaw M a y) := by unfold restLaw; infer_instance
  rw [lintegral_I_split M L hnorm hsmooth y hall a F hF]
  have hG : Measurable (fun x => ∫⁻ v, F (joinA a (x, v)) ∂(restLaw M a y)) :=
    Measurable.lintegral_prod_right' (hF.comp (measurable_joinA a))
  rw [armLaw_shift M hnorm a hA (y a) (hall a) _ hG]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_proper_post M hnorm a hA (y a) (hall a)] with r hr
  have hall' : ∀ b, IsProperPrior M b (Function.update y a (U (y a) r) b) := by
    intro b
    by_cases h : b = a
    · subst h; simpa using hr
    · rw [Function.update_of_ne h]; exact hall b
  rw [lintegral_I_split M L hnorm hsmooth _ hall' a (fun ω => F (shiftA a r ω))
    (hF.comp (measurable_shiftA a r)), restLaw_update, Function.update_self]
  refine lintegral_congr fun x => lintegral_congr fun v => ?_
  rw [shiftA_joinA]

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

theorem measurable_shiftA_joint (a : Fin K) :
    Measurable (fun p : ℝ × Outcome K => shiftA a p.1 p.2) := by
  refine measurable_pi_lambda _ fun b => ?_
  by_cases h : b = a
  · subst h
    have : (fun p : ℝ × Outcome K => shiftA b p.1 p.2 b) =
        fun p => ((p.2 b).1, consR (p.1, (p.2 b).2)) := by
      funext p; simp [shiftA]
    rw [this]
    exact (measurable_fst.comp ((measurable_pi_apply b).comp measurable_snd)).prodMk
      (measurable_consR.comp (measurable_fst.prodMk
        (measurable_snd.comp ((measurable_pi_apply b).comp measurable_snd))))
  · have : (fun p : ℝ × Outcome K => shiftA a p.1 p.2 b) = fun p => p.2 b := by
      funext p; simp [shiftA, Function.update_of_ne h]
    rw [this]; exact (measurable_pi_apply b).comp measurable_snd

theorem measurable_lint_shift (M : NEFModel K) (hnorm : IsNormalized M)
    (hA : ∀ b, Measurable (M.A b)) (y : Fin K → ℝ × ℝ) (a : Fin K)
    (G : Outcome K → ENNReal) (hG : Measurable G) :
    Measurable (fun r => ∫⁻ ω, G (shiftA a r ω) ∂(I M (Function.update y a (U (y a) r)))) := by
  have hu : Measurable (fun r : ℝ => Function.update y a (U (y a) r)) := by
    refine measurable_pi_lambda _ fun b => ?_
    by_cases h : b = a
    · subst h; simp only [Function.update_self]; unfold U; fun_prop
    · simp only [Function.update_of_ne h]; exact measurable_const
  exact Measurable.lintegral_kernel_prod_right' (κ := (IK M hnorm hA).comap _ hu)
    (f := fun p : ℝ × Outcome K => G (shiftA a p.1 p.2)) (hG.comp (measurable_shiftA_joint a))

/-- Bochner version of the shift identity (Remark 9). -/
theorem I_shift_integral (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (a : Fin K) (F : Outcome K → ℝ) (hF : Measurable F) (hFi : Integrable F (I M y)) :
    (∀ᵐ r ∂(predLaw M a (y a)),
      Integrable (fun ω => F (shiftA a r ω)) (I M (Function.update y a (U (y a) r)))) ∧
    Integrable (fun r => ∫ ω, F (shiftA a r ω) ∂(I M (Function.update y a (U (y a) r))))
      (predLaw M a (y a)) ∧
    ∫ r, (∫ ω, F (shiftA a r ω) ∂(I M (Function.update y a (U (y a) r)))) ∂(predLaw M a (y a)) =
      ∫ ω, F ω ∂(I M y) := by
  have hA : ∀ b, Measurable (M.A b) := fun b => (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A b) from (hsmooth b).1)).1.continuous.measurable
  set y' : ℝ → Fin K → ℝ × ℝ := fun r => Function.update y a (U (y a) r) with hy'
  have hpos := I_shift M L hnorm hsmooth y hall a (fun ω => ENNReal.ofReal (F ω)) (by fun_prop)
  have hneg := I_shift M L hnorm hsmooth y hall a (fun ω => ENNReal.ofReal (- F ω)) (by fun_prop)
  have hnrm := I_shift M L hnorm hsmooth y hall a (fun ω => ‖F ω‖ₑ) (by fun_prop)
  have hfin : ∫⁻ ω, ‖F ω‖ₑ ∂(I M y) < ⊤ := hFi.2
  have hpf : ∫⁻ ω, ENNReal.ofReal (F ω) ∂(I M y) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun ω => by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)) hfin
  have hnf : ∫⁻ ω, ENNReal.ofReal (- F ω) ∂(I M y) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun ω => by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)) hfin
  have hmeas : ∀ G : Outcome K → ENNReal, Measurable G →
      Measurable (fun r => ∫⁻ ω, G (shiftA a r ω) ∂(I M (y' r))) := fun G hG =>
    measurable_lint_shift M hnorm hA y a G hG
  have hae : ∀ᵐ r ∂(predLaw M a (y a)), ∫⁻ ω, ‖F (shiftA a r ω)‖ₑ ∂(I M (y' r)) < ⊤ :=
    ae_lt_top (hmeas (fun ω => ‖F ω‖ₑ) (by fun_prop)) (by rw [← hnrm]; exact hfin.ne)
  have hae_int : ∀ᵐ r ∂(predLaw M a (y a)),
      Integrable (fun ω => F (shiftA a r ω)) (I M (y' r)) := by
    filter_upwards [hae] with r hr
    exact ⟨(hF.comp (measurable_shiftA a r)).aestronglyMeasurable, hr⟩
  have heq : (fun r => ∫ ω, F (shiftA a r ω) ∂(I M (y' r))) =ᵐ[predLaw M a (y a)]
      fun r => (∫⁻ ω, ENNReal.ofReal (F (shiftA a r ω)) ∂(I M (y' r))).toReal -
        (∫⁻ ω, ENNReal.ofReal (- F (shiftA a r ω)) ∂(I M (y' r))).toReal := by
    filter_upwards [hae_int] with r hr
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hr
  have hP : Integrable (fun r => (∫⁻ ω, ENNReal.ofReal (F (shiftA a r ω)) ∂(I M (y' r))).toReal)
      (predLaw M a (y a)) :=
    integrable_toReal_of_lintegral_ne_top (hmeas (fun ω => ENNReal.ofReal (F ω)) (by fun_prop)).aemeasurable
      (by rw [← hpos]; exact hpf.ne)
  have hN : Integrable (fun r => (∫⁻ ω, ENNReal.ofReal (- F (shiftA a r ω)) ∂(I M (y' r))).toReal)
      (predLaw M a (y a)) :=
    integrable_toReal_of_lintegral_ne_top (hmeas (fun ω => ENNReal.ofReal (- F ω)) (by fun_prop)).aemeasurable
      (by rw [← hneg]; exact hnf.ne)
  refine ⟨hae_int, (hP.sub hN).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub hP hN,
    integral_toReal (hmeas (fun ω => ENNReal.ofReal (F ω)) (by fun_prop)).aemeasurable
      (ae_lt_top (hmeas (fun ω => ENNReal.ofReal (F ω)) (by fun_prop))
        (by rw [← hpos]; exact hpf.ne)),
    integral_toReal (hmeas (fun ω => ENNReal.ofReal (- F ω)) (by fun_prop)).aemeasurable
      (ae_lt_top (hmeas (fun ω => ENNReal.ofReal (- F ω)) (by fun_prop))
        (by rw [← hneg]; exact hnf.ne)),
    ← hpos, ← hneg, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hFi]

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

/-- The payoff array `μ̂_{b,i}(ω)` at belief `y`. -/
noncomputable def mhArr (M : NEFModel K) (y : Fin K → ℝ × ℝ) (ω : Outcome K) : Fin K → ℕ → ℝ :=
  fun b i => muHat M y b i ω

/-- VZ inner value `max_{m ∈ 𝒩_n} Σ_b S_{b,m_b}`. -/
noncomputable def Qall [NeZero K] (M : NEFModel K) (n : ℕ) (y : Fin K → ℝ × ℝ) (ω : Outcome K) : ℝ :=
  (allocSet K n).sup' (allocSet_nonempty n) (fun m => allocPayoff (mhArr M y ω) m)

/-- Allocations of `n + 1` pulls that pull arm `a` at least once. -/
def allocSetA (a : Fin K) (n : ℕ) : Finset (Fin K → ℕ) :=
  (allocSet K (n + 1)).filter (fun m => 1 ≤ m a)

theorem mem_allocSet (n : ℕ) (m : Fin K → ℕ) : m ∈ allocSet K n ↔ ∑ b, m b = n := by
  simp [allocSet, Finset.Nat.mem_antidiagonalTuple]

theorem allocSetA_nonempty (a : Fin K) (n : ℕ) : (allocSetA a n).Nonempty := by
  refine ⟨Pi.single a (n + 1), ?_⟩
  simp [allocSetA, mem_allocSet]

/-- VZ inner value `Q_a` at horizon `n + 1`: allocations pulling `a` at least once. -/
noncomputable def Qa (M : NEFModel K) (n : ℕ) (y : Fin K → ℝ × ℝ) (a : Fin K) (ω : Outcome K) : ℝ :=
  (allocSetA a n).sup' (allocSetA_nonempty a n) (fun m => allocPayoff (mhArr M y ω) m)

theorem muHat_zero (M : NEFModel K) (y : Fin K → ℝ × ℝ) (a : Fin K) (ω : Outcome K) :
    muHat M y a 0 ω = muBar M a (y a) := by
  simp [muHat]

theorem muHat_shiftA_ne (M : NEFModel K) (y : Fin K → ℝ × ℝ) (a b : Fin K) (h : b ≠ a)
    (r : ℝ) (i : ℕ) (ω : Outcome K) :
    muHat M y b i (shiftA a r ω) = muHat M (Function.update y a (U (y a) r)) b i ω := by
  simp [muHat, shiftA, Function.update_of_ne h]

theorem muHat_shiftA_succ (M : NEFModel K) (y : Fin K → ℝ × ℝ) (a : Fin K)
    (r : ℝ) (i : ℕ) (ω : Outcome K) :
    muHat M y a (i + 1) (shiftA a r ω) = muHat M (Function.update y a (U (y a) r)) a i ω := by
  unfold muHat
  have h1 : (shiftA a r ω a).2 = consR (r, (ω a).2) := by simp [shiftA]
  have h2 : ∑ j ∈ Finset.range (i + 1), (shiftA a r ω a).2 j = r + ∑ j ∈ Finset.range i, (ω a).2 j := by
    rw [h1]; exact Ssum_consR r (ω a).2 i
  rw [h2, Function.update_self]
  congr 1
  unfold U
  ext
  · simp only; ring
  · simp only; push_cast; ring

theorem allocPayoff_split (f : Fin K → ℕ → ℝ) (m : Fin K → ℕ) (a : Fin K) :
    allocPayoff f m = ∑ i ∈ Finset.range (m a), f a i +
      ∑ b ∈ Finset.univ.erase a, ∑ i ∈ Finset.range (m b), f b i := by
  unfold allocPayoff
  exact (Finset.add_sum_erase _ (fun b => ∑ i ∈ Finset.range (m b), f b i) (Finset.mem_univ a)).symm

theorem payoff_shift (M : NEFModel K) (y : Fin K → ℝ × ℝ) (a : Fin K) (r : ℝ) (ω : Outcome K)
    (m : Fin K → ℕ) :
    allocPayoff (mhArr M y (shiftA a r ω)) (Function.update m a (m a + 1)) =
      muBar M a (y a) + allocPayoff (mhArr M (Function.update y a (U (y a) r)) ω) m := by
  rw [allocPayoff_split _ _ a, allocPayoff_split _ _ a, Function.update_self,
    Finset.sum_range_succ']
  have e1 : ∀ b ∈ Finset.univ.erase a,
      ∑ i ∈ Finset.range (Function.update m a (m a + 1) b), mhArr M y (shiftA a r ω) b i =
      ∑ i ∈ Finset.range (m b), mhArr M (Function.update y a (U (y a) r)) ω b i := by
    intro b hb
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    rw [Function.update_of_ne hba]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact muHat_shiftA_ne M y a b hba r i ω
  rw [Finset.sum_congr rfl e1]
  have e2 : ∀ i ∈ Finset.range (m a), mhArr M y (shiftA a r ω) a (i + 1) =
      mhArr M (Function.update y a (U (y a) r)) ω a i := fun i _ => muHat_shiftA_succ M y a r i ω
  rw [Finset.sum_congr rfl e2]
  have e3 : mhArr M y (shiftA a r ω) a 0 = muBar M a (y a) := muHat_zero M y a _
  rw [e3]; ring

theorem Qa_shift [NeZero K] (M : NEFModel K) (n : ℕ) (y : Fin K → ℝ × ℝ) (a : Fin K) (r : ℝ)
    (ω : Outcome K) :
    Qa M n y a (shiftA a r ω) = muBar M a (y a) + Qall M n (Function.update y a (U (y a) r)) ω := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun m' hm' => ?_
    simp only [allocSetA, Finset.mem_filter, mem_allocSet] at hm'
    set m := Function.update m' a (m' a - 1) with hm
    have hmm : Function.update m a (m a + 1) = m' := by
      funext b
      by_cases h : b = a
      · subst h; simp [hm]; omega
      · simp [hm, Function.update_of_ne h]
    have hmem : m ∈ allocSet K n := by
      rw [mem_allocSet]
      have := Finset.sum_update_of_mem (Finset.mem_univ a) m' (m' a - 1)
      rw [hm]
      have h2 := Finset.add_sum_erase Finset.univ m' (Finset.mem_univ a)
      rw [this, Finset.sdiff_singleton_eq_erase]
      omega
    rw [← hmm, payoff_shift]
    have := Finset.le_sup' (fun m => allocPayoff (mhArr M (Function.update y a (U (y a) r)) ω) m) hmem
    unfold Qall
    linarith
  · have : Qall M n (Function.update y a (U (y a) r)) ω ≤ Qa M n y a (shiftA a r ω) - muBar M a (y a) := by
      refine Finset.sup'_le _ _ fun m hm => ?_
      rw [mem_allocSet] at hm
      have hmem : Function.update m a (m a + 1) ∈ allocSetA a n := by
        simp only [allocSetA, Finset.mem_filter, mem_allocSet, Function.update_self]
        refine ⟨?_, by omega⟩
        rw [Finset.sum_update_of_mem (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]
        have h2 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ a)
        omega
      have := Finset.le_sup' (fun m => allocPayoff (mhArr M y (shiftA a r ω)) m) hmem
      rw [payoff_shift] at this
      unfold Qa; linarith
    linarith

theorem abs_allocPayoff_le (f : Fin K → ℕ → ℝ) (n : ℕ) (m : Fin K → ℕ) (hm : ∀ b, m b ≤ n) :
    |allocPayoff f m| ≤ ∑ b, ∑ i ∈ Finset.range n, |f b i| := by
  unfold allocPayoff
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (hm b))
    fun i _ _ => abs_nonneg _

theorem abs_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ s, |g i| ≤ B) : |s.sup' hs g| ≤ B := by
  rw [abs_le]
  constructor
  · obtain ⟨i, hi⟩ := hs
    have := (abs_le.mp (h i hi)).1
    exact this.trans (Finset.le_sup' g hi)
  · exact Finset.sup'_le _ _ fun i hi => (abs_le.mp (h i hi)).2

theorem le_of_mem_allocSet (n : ℕ) (m : Fin K → ℕ) (hm : m ∈ allocSet K n) (b : Fin K) : m b ≤ n := by
  rw [mem_allocSet] at hm
  rw [← hm]
  exact Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

theorem measurable_allocPayoff (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (y : Fin K → ℝ × ℝ) (m : Fin K → ℕ) :
    Measurable (fun ω => allocPayoff (mhArr M y ω) m) := by
  unfold allocPayoff mhArr
  exact Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun i _ =>
    measurable_muHat M L hnorm hsmooth y b i

theorem measurable_Qall [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (n : ℕ) (y : Fin K → ℝ × ℝ) : Measurable (Qall M n y) := by
  have := Finset.measurable_sup' (allocSet_nonempty (K := K) n)
    (f := fun m ω => allocPayoff (mhArr M y ω) m)
    (fun m _ => measurable_allocPayoff M L hnorm hsmooth y m)
  convert this using 1
  funext ω; unfold Qall; rw [Finset.sup'_apply]

theorem measurable_Qa (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (n : ℕ) (y : Fin K → ℝ × ℝ) (a : Fin K) :
    Measurable (Qa M n y a) := by
  have := Finset.measurable_sup' (allocSetA_nonempty a n)
    (f := fun m ω => allocPayoff (mhArr M y ω) m)
    (fun m _ => measurable_allocPayoff M L hnorm hsmooth y m)
  convert this using 1
  funext ω; unfold Qa; rw [Finset.sup'_apply]

theorem integrable_hatSum (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (n : ℕ) :
    Integrable (fun ω => ∑ b, ∑ i ∈ Finset.range n, |muHat M y b i ω|) (I M y) :=
  integrable_finset_sum _ fun b _ => integrable_finset_sum _ fun i _ =>
    (hat_subG_I M L hnorm hsmooth y hall b i).1.abs

theorem integrable_Qall [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (n : ℕ) :
    Integrable (Qall M n y) (I M y) := by
  refine Integrable.mono' (integrable_hatSum M L hnorm hsmooth y hall n)
    (measurable_Qall M L hnorm hsmooth n y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_sup'_le _ _ _ _ fun m hm => abs_allocPayoff_le _ n m (le_of_mem_allocSet n m hm)

theorem integrable_Qa (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (n : ℕ)
    (a : Fin K) : Integrable (Qa M n y a) (I M y) := by
  refine Integrable.mono' (integrable_hatSum M L hnorm hsmooth y hall (n + 1))
    (measurable_Qa M L hnorm hsmooth n y a).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  refine abs_sup'_le _ _ _ _ fun m hm => abs_allocPayoff_le _ (n + 1) m ?_
  simp only [allocSetA, Finset.mem_filter] at hm
  exact le_of_mem_allocSet (n + 1) m hm.1

/-- Bellman identity for the IRS.V-Zero performance bound (Proposition 7 / Remark 10):
`μ̄_a + 𝔼_r W^{VZ}(n, y^{a,r}) = 𝔼_{ℐ(y)}[Q_a(n+1)]`. -/
theorem vz_bellman [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (a : Fin K) (n : ℕ) :
    Integrable (fun r => WVZ M n (Function.update y a (U (y a) r))) (predLaw M a (y a)) ∧
    muBar M a (y a) + ∫ r, WVZ M n (Function.update y a (U (y a) r)) ∂(predLaw M a (y a)) =
      ∫ ω, Qa M n y a ω ∂(I M y) := by
  have hA : Measurable (M.A a) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A a) from (hsmooth a).1)).1.continuous.measurable
  haveI := predLaw_isProb M hnorm a hA (y a) (hall a)
  obtain ⟨-, h2, h3⟩ := I_shift_integral M L hnorm hsmooth y hall a (Qa M n y a)
    (measurable_Qa M L hnorm hsmooth n y a) (integrable_Qa M L hnorm hsmooth y hall n a)
  have hae : (fun r => ∫ ω, Qa M n y a (shiftA a r ω) ∂(I M (Function.update y a (U (y a) r))))
      =ᵐ[predLaw M a (y a)]
      fun r => muBar M a (y a) + WVZ M n (Function.update y a (U (y a) r)) := by
    filter_upwards [ae_proper_post M hnorm a hA (y a) (hall a)] with r hr
    have hall' : ∀ b, IsProperPrior M b (Function.update y a (U (y a) r) b) := by
      intro b
      by_cases h : b = a
      · subst h; simpa using hr
      · rw [Function.update_of_ne h]; exact hall b
    haveI := I_isProb M L hnorm hsmooth _ hall'
    simp_rw [Qa_shift]
    rw [integral_add (integrable_const _) (integrable_Qall M L hnorm hsmooth _ hall' n),
      integral_const, probReal_univ, one_smul]
    rfl
  have hint : Integrable (fun r => WVZ M n (Function.update y a (U (y a) r))) (predLaw M a (y a)) := by
    have := (h2.congr hae).sub (integrable_const (muBar M a (y a)))
    refine this.congr (Filter.Eventually.of_forall fun r => ?_)
    simp
  refine ⟨hint, ?_⟩
  rw [← h3, integral_congr_ae hae, integral_add (integrable_const _) hint, integral_const,
    probReal_univ, one_smul]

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

/-- Moving one pull from arm `A` to arm `b ≠ A` changes the payoff by
`- f A (N A - 1) + f b (N b)`. -/
theorem payoff_move (f : Fin K → ℕ → ℝ) (N : Fin K → ℕ) (A b : Fin K) (hb : b ≠ A)
    (hA : 1 ≤ N A) :
    allocPayoff f (Function.update (Function.update N A (N A - 1)) b (N b + 1)) =
      allocPayoff f N - f A (N A - 1) + f b (N b) := by
  set N' := Function.update (Function.update N A (N A - 1)) b (N b + 1) with hN'
  have hd : allocPayoff f N' - allocPayoff f N =
      ∑ c, (∑ i ∈ Finset.range (N' c), f c i - ∑ i ∈ Finset.range (N c), f c i) := by
    unfold allocPayoff; rw [Finset.sum_sub_distrib]
  rw [Finset.sum_eq_add_of_mem A b (Finset.mem_univ A) (Finset.mem_univ b) hb.symm
    (fun c _ hc => by
      have h1 : N' c = N c := by
        rw [hN', Function.update_of_ne hc.2, Function.update_of_ne hc.1]
      rw [h1, sub_self])] at hd
  have hNA : N' A = N A - 1 := by rw [hN', Function.update_of_ne hb.symm, Function.update_self]
  have hNb : N' b = N b + 1 := by rw [hN', Function.update_self]
  rw [hNA, hNb, Finset.sum_range_succ] at hd
  have hA' : N A = (N A - 1) + 1 := by omega
  have e : ∑ i ∈ Finset.range (N A), f A i = ∑ i ∈ Finset.range (N A - 1), f A i + f A (N A - 1) := by
    conv_lhs => rw [hA']
    rw [Finset.sum_range_succ]
  rw [e] at hd
  linarith

theorem mem_allocSet_move (n : ℕ) (N : Fin K → ℕ) (hN : N ∈ allocSet K n) (A b : Fin K)
    (hb : b ≠ A) (hA : 1 ≤ N A) :
    Function.update (Function.update N A (N A - 1)) b (N b + 1) ∈ allocSet K n := by
  rw [mem_allocSet] at hN ⊢
  have h1 := Finset.add_sum_erase Finset.univ N (Finset.mem_univ A)
  have h2 := Finset.add_sum_erase (Finset.univ.erase A) N (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
  set N' := Function.update (Function.update N A (N A - 1)) b (N b + 1) with hN'
  have h3 := Finset.add_sum_erase Finset.univ N' (Finset.mem_univ A)
  have h4 := Finset.add_sum_erase (Finset.univ.erase A) N' (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
  have h5 : ∑ c ∈ (Finset.univ.erase A).erase b, N' c = ∑ c ∈ (Finset.univ.erase A).erase b, N c := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc
    have hcA : c ≠ A := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
    rw [hN', Function.update_of_ne hcb, Function.update_of_ne hcA]
  have hNA : N' A = N A - 1 := by rw [hN', Function.update_of_ne hb.symm, Function.update_self]
  have hNb : N' b = N b + 1 := by rw [hN', Function.update_self]
  omega

/-- Optimal allocation of `n + 1` pulls in world `ω`. -/
noncomputable def nStar (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ)) (M : NEFModel K) (n : ℕ)
    (y : Fin K → ℝ × ℝ) (ω : Outcome K) : Fin K → ℕ :=
  asel (n + 1) (mhArr M y ω)

/-- The arm IRS.V-Zero plays in world `ω` (most pulls in the optimal allocation). -/
noncomputable def Avz (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ)) (sel : (Fin K → ℝ) → Fin K)
    (M : NEFModel K) (n : ℕ) (y : Fin K → ℝ × ℝ) (ω : Outcome K) : Fin K :=
  sel (fun b => ((nStar asel M n y ω b : ℕ) : ℝ))

theorem nStar_Avz_pos (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ)) (sel : (Fin K → ℝ) → Fin K)
    (hasel : IsOptAllocSel asel) (hsel : IsArgmaxSel sel) (M : NEFModel K) (n : ℕ)
    (y : Fin K → ℝ × ℝ) (ω : Outcome K) :
    1 ≤ nStar asel M n y ω (Avz asel sel M n y ω) := by
  have hmem := (hasel (n + 1) (mhArr M y ω)).1
  rw [mem_allocSet] at hmem
  obtain ⟨b, hb⟩ : ∃ b, 1 ≤ nStar asel M n y ω b := by
    by_contra h
    push Not at h
    have : ∑ b, nStar asel M n y ω b = 0 :=
      Finset.sum_eq_zero fun b _ => by have := h b; omega
    unfold nStar at this; omega
  have := hsel (fun b => ((nStar asel M n y ω b : ℕ) : ℝ)) b
  unfold Avz
  exact_mod_cast hb.trans (by exact_mod_cast this)

theorem Qall_eq_nStar [NeZero K] (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ))
    (hasel : IsOptAllocSel asel) (M : NEFModel K) (n : ℕ) (y : Fin K → ℝ × ℝ) (ω : Outcome K) :
    Qall M (n + 1) y ω = allocPayoff (mhArr M y ω) (nStar asel M n y ω) := by
  obtain ⟨hmem, hopt⟩ := hasel (n + 1) (mhArr M y ω)
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun m hm => hopt m hm
  · exact Finset.le_sup' (fun m => allocPayoff (mhArr M y ω) m) hmem

/-- Path maximum `max_{0 ≤ k ≤ n} μ̂_{a,k}`. -/
noncomputable def pMax (M : NEFModel K) (y : Fin K → ℝ × ℝ) (a : Fin K) (n : ℕ) (ω : Outcome K) : ℝ :=
  runMax (fun k => muHat M y a k ω) n

/-- Path minimum `min_{0 ≤ k ≤ n} μ̂_{a,k}`. -/
noncomputable def pMin (M : NEFModel K) (y : Fin K → ℝ × ℝ) (a : Fin K) (n : ℕ) (ω : Outcome K) : ℝ :=
  - runMax (fun k => - muHat M y a k ω) n

theorem le_runMax (f : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n) : f k ≤ runMax f n := by
  rw [runMax_eq_sup']
  exact Finset.le_sup' f (by simp; omega)

theorem le_pMax (M : NEFModel K) (y : Fin K → ℝ × ℝ) (a : Fin K) (n k : ℕ) (hk : k ≤ n)
    (ω : Outcome K) : muHat M y a k ω ≤ pMax M y a n ω :=
  le_runMax (fun k => muHat M y a k ω) n k hk

theorem pMin_le (M : NEFModel K) (y : Fin K → ℝ × ℝ) (a : Fin K) (n k : ℕ) (hk : k ≤ n)
    (ω : Outcome K) : pMin M y a n ω ≤ muHat M y a k ω := by
  have := le_runMax (fun k => - muHat M y a k ω) n k hk
  unfold pMin; linarith

/-- Corrected Lemma 3(3): pointwise instantaneous suboptimality of forcing arm `b` first, at
horizon `n + 1`. -/
theorem vz_pointwise [NeZero K] (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ))
    (sel : (Fin K → ℝ) → Fin K) (hasel : IsOptAllocSel asel) (hsel : IsArgmaxSel sel)
    (M : NEFModel K) (n : ℕ) (y : Fin K → ℝ × ℝ) (ω : Outcome K) (b : Fin K) :
    Qall M (n + 1) y ω - Qa M n y b ω ≤
      pMax M y (Avz asel sel M n y ω) n ω - pMin M y b n ω := by
  rw [Qall_eq_nStar asel hasel M n y ω]
  set A := Avz asel sel M n y ω with hAdef
  set N := nStar asel M n y ω with hN
  have hApos : 1 ≤ N A := nStar_Avz_pos asel sel hasel hsel M n y ω
  have hNmem : N ∈ allocSet K (n + 1) := (hasel (n + 1) (mhArr M y ω)).1
  by_cases hbA : b = A
  · -- N pulls b at least once, so Q_b ≥ payoff N
    have hmem : N ∈ allocSetA b n := by
      simp only [allocSetA, Finset.mem_filter]; exact ⟨hNmem, hbA ▸ hApos⟩
    have h1 : allocPayoff (mhArr M y ω) N ≤ Qa M n y b ω :=
      Finset.le_sup' (fun m => allocPayoff (mhArr M y ω) m) hmem
    have h2 := le_pMax M y A n 0 (Nat.zero_le _) ω
    have h3 := pMin_le M y b n 0 (Nat.zero_le _) ω
    rw [hbA] at h3 h1 ⊢
    linarith
  · set N' := Function.update (Function.update N A (N A - 1)) b (N b + 1) with hN'
    have hmem : N' ∈ allocSetA b n := by
      simp only [allocSetA, Finset.mem_filter]
      refine ⟨mem_allocSet_move (n + 1) N hNmem A b hbA hApos, ?_⟩
      rw [hN', Function.update_self]; omega
    have h1 : allocPayoff (mhArr M y ω) N' ≤ Qa M n y b ω :=
      Finset.le_sup' (fun m => allocPayoff (mhArr M y ω) m) hmem
    rw [payoff_move _ N A b hbA hApos] at h1
    have hsum := (mem_allocSet (n + 1) N).mp hNmem
    have hNb : N b ≤ n := by
      have := Finset.add_sum_erase Finset.univ N (Finset.mem_univ A)
      have h2 := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hbA, Finset.mem_univ b⟩)
      omega
    have hNA : N A - 1 ≤ n := by
      have := le_of_mem_allocSet (n + 1) N hNmem A; omega
    have h2 := le_pMax M y A n (N A - 1) hNA ω
    have h3 := pMin_le M y b n (N b) hNb ω
    simp only [mhArr] at h1
    linarith

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

/-- `Q_a` as a maximum over allocations of the remaining `n` pulls, with one extra pull of `a`. -/
theorem Qa_eq_sup_update [NeZero K] (M : NEFModel K) (n : ℕ) (y : Fin K → ℝ × ℝ) (a : Fin K)
    (ω : Outcome K) :
    Qa M n y a ω = (allocSet K n).sup' (allocSet_nonempty n)
      (fun m => allocPayoff (fun b i => muHat M y b i ω) (Function.update m a (m a + 1))) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun m' hm' => ?_
    simp only [allocSetA, Finset.mem_filter, mem_allocSet] at hm'
    set m := Function.update m' a (m' a - 1) with hm
    have hmm : Function.update m a (m a + 1) = m' := by
      funext b
      by_cases h : b = a
      · subst h; simp [hm]; omega
      · simp [hm, Function.update_of_ne h]
    have hmem : m ∈ allocSet K n := by
      rw [mem_allocSet]
      have h1 := Finset.add_sum_erase Finset.univ m' (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ a)
      have h3 : ∑ b ∈ Finset.univ.erase a, m b = ∑ b ∈ Finset.univ.erase a, m' b :=
        Finset.sum_congr rfl fun b hb => by
          rw [hm, Function.update_of_ne (Finset.ne_of_mem_erase hb)]
      have h4 : m a = m' a - 1 := by rw [hm, Function.update_self]
      omega
    have := Finset.le_sup' (fun m => allocPayoff (fun b i => muHat M y b i ω)
      (Function.update m a (m a + 1))) hmem
    rw [hmm] at this
    exact this
  · refine Finset.sup'_le _ _ fun m hm => ?_
    have hmem : Function.update m a (m a + 1) ∈ allocSetA a n := by
      simp only [allocSetA, Finset.mem_filter, mem_allocSet, Function.update_self]
      refine ⟨?_, by omega⟩
      rw [mem_allocSet] at hm
      have h1 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase Finset.univ (Function.update m a (m a + 1))
        (Finset.mem_univ a)
      have h3 : ∑ b ∈ Finset.univ.erase a, Function.update m a (m a + 1) b =
          ∑ b ∈ Finset.univ.erase a, m b :=
        Finset.sum_congr rfl fun b hb => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
      rw [Function.update_self] at h2
      omega
    exact Finset.le_sup' (fun m => allocPayoff (mhArr M y ω) m) hmem

/-- Remark 10 / eq. (203) for IRS.V-Zero. -/
theorem remark10_vz [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (a : Fin K) (n : ℕ) :
    Integrable (fun r => WVZ M n (Function.update y a (U (y a) r))) (predLaw M a (y a)) ∧
    ∫ ω, (allocSet K n).sup' (allocSet_nonempty n)
        (fun m => allocPayoff (fun b i => muHat M y b i ω) (Function.update m a (m a + 1)))
        ∂(I M y) =
      muBar M a (y a) +
        ∫ r, WVZ M n (Function.update y a (U (y a) r)) ∂(predLaw M a (y a)) := by
  obtain ⟨h1, h2⟩ := vz_bellman M L hnorm hsmooth y hall a n
  refine ⟨h1, ?_⟩
  rw [h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    (Qa_eq_sup_update M n y a ω).symm)

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

variable {K : ℕ}

/-- A priori bound `|V(π, n, y)| ≤ n · 𝔼[Σ_b |μ_b|]` for any belief-Markov policy. -/
theorem V_abs_le [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (p : Policy K)
    (hpm : ∀ n a, Measurable (fun y => (p n y {a}).toReal))
    (hp1 : ∀ n y, (∀ b, IsProperPrior M b (y b)) → ∑ a, (p n y {a}).toReal = 1) (n : ℕ) :
    ∀ y : Fin K → ℝ × ℝ, (∀ b, IsProperPrior M b (y b)) →
      |V M p n y| ≤ n * aT M y ∧
      ∀ a, Integrable (fun r => V M p n (Function.update y a (U (y a) r))) (predLaw M a (y a)) := by
  have hA : ∀ b, Measurable (M.A b) := fun b => (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A b) from (hsmooth b).1)).1.continuous.measurable
  -- integrability and the integral bound from a pointwise bound
  have key : ∀ n : ℕ, (∀ y : Fin K → ℝ × ℝ, (∀ b, IsProperPrior M b (y b)) →
      |V M p n y| ≤ n * aT M y) → ∀ y : Fin K → ℝ × ℝ, (∀ b, IsProperPrior M b (y b)) → ∀ a,
      Integrable (fun r => V M p n (Function.update y a (U (y a) r))) (predLaw M a (y a)) ∧
      |∫ r, V M p n (Function.update y a (U (y a) r)) ∂(predLaw M a (y a))| ≤ n * aT M y := by
    intro n IH y hall a
    have := predLaw_isProb M hnorm a (hA a) (y a) (hall a)
    set pr := predLaw M a (y a)
    set y' : ℝ → Fin K → ℝ × ℝ := fun r => Function.update y a (U (y a) r) with hy'
    have hgood : ∀ᵐ r ∂pr, (∀ b, IsProperPrior M b (y' r b)) := by
      filter_upwards [ae_proper_post M hnorm a (hA a) (y a) (hall a)] with r hr
      intro b
      by_cases h : b = a
      · subst h; simpa [y'] using hr
      · simpa [y', Function.update_of_ne h] using hall b
    obtain ⟨-, hai⟩ := integrable_maxArm_mu M L hnorm hsmooth y hall
    have ham : Measurable (fun θ : Fin K → ℝ => ∑ b, |mu M b (θ b)|) :=
      Finset.measurable_sum _ fun b _ => ((measurable_mu M L hnorm hsmooth b).comp
        (measurable_pi_apply b)).abs
    obtain ⟨-, hAi, hAeq⟩ := priorLaw_mixture M hnorm hA y hall a _ ham hai
    have hVm : Measurable (fun r => V M p n (y' r)) := by
      refine (measurable_V M L hnorm hsmooth p hpm n).comp ?_
      simp only [y', U]; fun_prop
    have hVbd : ∀ᵐ r ∂pr, |V M p n (y' r)| ≤ n * aT M (y' r) := by
      filter_upwards [hgood] with r hr
      exact IH (y' r) hr
    have hVi : Integrable (fun r => V M p n (y' r)) pr := by
      refine Integrable.mono' (hAi.const_mul n) hVm.aestronglyMeasurable ?_
      filter_upwards [hVbd] with r hr
      rw [Real.norm_eq_abs]; unfold aT at hr; exact hr
    refine ⟨hVi, ?_⟩
    calc |∫ r, V M p n (y' r) ∂pr| ≤ ∫ r, |V M p n (y' r)| ∂pr := abs_integral_le_integral_abs
      _ ≤ ∫ r, (n : ℝ) * aT M (y' r) ∂pr :=
          integral_mono_ae hVi.abs (by unfold aT; exact hAi.const_mul n) hVbd
      _ = n * aT M y := by
          rw [integral_const_mul]; unfold aT; rw [hAeq]
  have hbd : ∀ n : ℕ, ∀ y : Fin K → ℝ × ℝ, (∀ b, IsProperPrior M b (y b)) →
      |V M p n y| ≤ n * aT M y := by
    intro n
    induction n with
    | zero => intro y _; simp [V]
    | succ n ih =>
      intro y hall
      have hsum := hp1 (n + 1) y hall
      set q : Fin K → ℝ := fun a => (p (n + 1) y {a}).toReal with hq
      have hq0 : ∀ a, 0 ≤ q a := fun a => ENNReal.toReal_nonneg
      have hV : V M p (n + 1) y = ∑ a, q a * (muBar M a (y a) +
          ∫ r, V M p n (Function.update y a (U (y a) r)) ∂(predLaw M a (y a))) := by
        simp only [V]; rfl
      rw [hV]
      have hb : ∀ a, |q a * (muBar M a (y a) +
          ∫ r, V M p n (Function.update y a (U (y a) r)) ∂(predLaw M a (y a)))| ≤
            q a * ((n + 1) * aT M y) := by
        intro a
        rw [abs_mul, abs_of_nonneg (hq0 a)]
        refine mul_le_mul_of_nonneg_left ?_ (hq0 a)
        calc _ ≤ |muBar M a (y a)| + |∫ r, V M p n (Function.update y a (U (y a) r))
              ∂(predLaw M a (y a))| := abs_add_le _ _
          _ ≤ aT M y + n * aT M y :=
              add_le_add (abs_muBar_le_aT M L hnorm hsmooth y hall a) (key n ih y hall a).2
          _ = (n + 1) * aT M y := by ring
      calc _ ≤ ∑ a, |q a * (muBar M a (y a) +
            ∫ r, V M p n (Function.update y a (U (y a) r)) ∂(predLaw M a (y a)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, q a * ((n + 1) * aT M y) := Finset.sum_le_sum fun a _ => hb a
        _ = ((n + 1 : ℕ) : ℝ) * aT M y := by
            rw [← Finset.sum_mul]; simp only [hq] at hsum ⊢; rw [hsum]; push_cast; ring
  intro y hall
  exact ⟨hbd n y hall, fun a => (key n (hbd n) y hall a).1⟩

theorem Qa_le_Qall [NeZero K] (M : NEFModel K) (n : ℕ) (y : Fin K → ℝ × ℝ) (a : Fin K)
    (ω : Outcome K) : Qa M n y a ω ≤ Qall M (n + 1) y ω := by
  unfold Qa Qall
  refine Finset.sup'_le _ _ fun m hm => ?_
  exact Finset.le_sup' (fun m => allocPayoff (mhArr M y ω) m) (Finset.mem_filter.mp hm).1

theorem WVZ_eq_Qall [NeZero K] (M : NEFModel K) (n : ℕ) (y : Fin K → ℝ × ℝ) :
    WVZ M n y = ∫ ω, Qall M n y ω ∂(I M y) := rfl

/-- Suboptimality decomposition (Proposition 6), recursive form, for any belief-Markov policy. -/
theorem vz_decomp [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (p : Policy K)
    (hpm : ∀ n a, Measurable (fun y => (p n y {a}).toReal))
    (hp1 : ∀ n y, (∀ b, IsProperPrior M b (y b)) → ∑ a, (p n y {a}).toReal = 1)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (n : ℕ) :
    WVZ M (n + 1) y - V M p (n + 1) y =
      ∑ a, (p (n + 1) y {a}).toReal *
          ∫ ω, (Qall M (n + 1) y ω - Qa M n y a ω) ∂(I M y) +
      ∑ a, (p (n + 1) y {a}).toReal *
          ∫ r, (WVZ M n (Function.update y a (U (y a) r)) -
            V M p n (Function.update y a (U (y a) r))) ∂(predLaw M a (y a)) := by
  haveI := I_isProb M L hnorm hsmooth y hall
  have hsum := hp1 (n + 1) y hall
  set q : Fin K → ℝ := fun a => (p (n + 1) y {a}).toReal with hq
  have hV : V M p (n + 1) y = ∑ a, q a * (muBar M a (y a) +
      ∫ r, V M p n (Function.update y a (U (y a) r)) ∂(predLaw M a (y a))) := by
    simp only [V]; rfl
  have hW : WVZ M (n + 1) y = ∑ a, q a * WVZ M (n + 1) y := by
    rw [← Finset.sum_mul]; simp only [hq] at hsum ⊢; rw [hsum, one_mul]
  have e : ∀ a, WVZ M (n + 1) y - (muBar M a (y a) +
      ∫ r, V M p n (Function.update y a (U (y a) r)) ∂(predLaw M a (y a))) =
      ∫ ω, (Qall M (n + 1) y ω - Qa M n y a ω) ∂(I M y) +
      ∫ r, (WVZ M n (Function.update y a (U (y a) r)) -
            V M p n (Function.update y a (U (y a) r))) ∂(predLaw M a (y a)) := by
    intro a
    obtain ⟨hWi, hbell⟩ := vz_bellman M L hnorm hsmooth y hall a n
    have hVi := (V_abs_le M L hnorm hsmooth p hpm hp1 n y hall).2 a
    rw [integral_sub (integrable_Qall M L hnorm hsmooth y hall (n + 1))
      (integrable_Qa M L hnorm hsmooth y hall n a), integral_sub hWi hVi, ← hbell,
      WVZ_eq_Qall]
    ring
  rw [hV, hW, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_sub, e a, mul_add]

/-- Weak duality for the V-Zero penalty: `V(π, n, y) ≤ W^{IRS.V-Zero}(n, y)` for any policy. -/
theorem V_le_WVZ [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (p : Policy K)
    (hpm : ∀ n a, Measurable (fun y => (p n y {a}).toReal))
    (hp1 : ∀ n y, (∀ b, IsProperPrior M b (y b)) → ∑ a, (p n y {a}).toReal = 1) (n : ℕ) :
    ∀ y : Fin K → ℝ × ℝ, (∀ b, IsProperPrior M b (y b)) → V M p n y ≤ WVZ M n y := by
  have hA : ∀ b, Measurable (M.A b) := fun b => (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A b) from (hsmooth b).1)).1.continuous.measurable
  induction n with
  | zero =>
    intro y hall
    simp only [V, WVZ]
    refine integral_nonneg fun ω => ?_
    have h0 : (0 : Fin K → ℕ) ∈ allocSet K 0 := by rw [mem_allocSet]; simp
    refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun m => allocPayoff (fun a i => muHat M y a i ω) m) h0)
    simp [allocPayoff]
  | succ n ih =>
    intro y hall
    haveI := I_isProb M L hnorm hsmooth y hall
    have hd := vz_decomp M L hnorm hsmooth p hpm hp1 y hall n
    have h1 : 0 ≤ ∑ a, (p (n + 1) y {a}).toReal *
        ∫ ω, (Qall M (n + 1) y ω - Qa M n y a ω) ∂(I M y) :=
      Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
        (integral_nonneg fun ω => sub_nonneg.mpr (Qa_le_Qall M n y a ω))
    have h2 : 0 ≤ ∑ a, (p (n + 1) y {a}).toReal *
        ∫ r, (WVZ M n (Function.update y a (U (y a) r)) -
          V M p n (Function.update y a (U (y a) r))) ∂(predLaw M a (y a)) := by
      refine Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg ?_
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_proper_post M hnorm a (hA a) (y a) (hall a)] with r hr
      have hall' : ∀ b, IsProperPrior M b (Function.update y a (U (y a) r) b) := by
        intro b
        by_cases h : b = a
        · subst h; simpa using hr
        · rw [Function.update_of_ne h]; exact hall b
      exact sub_nonneg.mpr (ih _ hall')
    linarith

/-- Probability matching (Proposition 7) for IRS.V-Zero: the policy plays `a` with the
probability that `a` is the arm the clairvoyant V-Zero solution plays first. -/
theorem vz_matching (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ)) (sel : (Fin K → ℝ) → Fin K)
    (hsel_meas : Measurable sel) (hasel_meas : ∀ T', Measurable (asel T'))
    (n : ℕ) (y : Fin K → ℝ × ℝ) (a : Fin K) :
    vzPol M asel sel (n + 1) y {a} = I M y {ω | Avz asel sel M n y ω = a} := by
  have hm : Measurable (fun ω => Avz asel sel M n y ω) := by
    unfold Avz nStar mhArr
    refine hsel_meas.comp (measurable_pi_lambda _ fun b => ?_)
    refine measurable_from_nat.comp ((measurable_pi_apply b).comp ((hasel_meas (n + 1)).comp ?_))
    exact measurable_pi_lambda _ fun c => measurable_pi_lambda _ fun i =>
      measurable_muHat M L hnorm hsmooth y c i
  have : vzPol M asel sel (n + 1) y = (I M y).map (fun ω => Avz asel sel M n y ω) := rfl
  rw [this, Measure.map_apply hm (measurableSet_singleton a)]
  rfl

theorem measurable_vzPol (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ)) (sel : (Fin K → ℝ) → Fin K)
    (hsel_meas : Measurable sel) (hasel_meas : ∀ T', Measurable (asel T')) (n : ℕ) (a : Fin K) :
    Measurable (fun y => (vzPol M asel sel n y {a}).toReal) := by
  have hA : ∀ b, Measurable (M.A b) := fun b => (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (M.A b) from (hsmooth b).1)).1.continuous.measurable
  have hjoint : Measurable (fun p : (Fin K → ℝ × ℝ) × Outcome K =>
      sel (fun b => ((asel n (fun c i => muHat M p.1 c i p.2) b : ℕ) : ℝ))) := by
    refine hsel_meas.comp (measurable_pi_lambda _ fun b => ?_)
    refine measurable_from_nat.comp ((measurable_pi_apply b).comp ((hasel_meas n).comp ?_))
    refine measurable_pi_lambda _ fun c => measurable_pi_lambda _ fun i => ?_
    unfold muHat
    exact (measurable_muBar M L hnorm hsmooth c).comp (by fun_prop)
  set t : Set ((Fin K → ℝ × ℝ) × Outcome K) :=
    {p | sel (fun b => ((asel n (fun c i => muHat M p.1 c i p.2) b : ℕ) : ℝ)) = a} with htdef
  have ht : MeasurableSet t := hjoint (measurableSet_singleton a)
  have hk := Kernel.measurable_kernel_prodMk_left (κ := IK M hnorm hA) ht
  have e : ∀ y, vzPol M asel sel n y {a} = IK M hnorm hA y (Prod.mk y ⁻¹' t) := by
    intro y
    have hBm : Measurable (fun ω => sel (fun b => ((asel n (fun c i => muHat M y c i ω) b : ℕ) : ℝ))) :=
      hsel_meas.comp (measurable_pi_lambda _ fun b =>
        measurable_from_nat.comp ((measurable_pi_apply b).comp ((hasel_meas n).comp
          (measurable_pi_lambda _ fun c => measurable_pi_lambda _ fun i =>
            measurable_muHat M L hnorm hsmooth y c i))))
    have h1 : vzPol M asel sel n y =
        (I M y).map (fun ω => sel (fun b => ((asel n (fun c i => muHat M y c i ω) b : ℕ) : ℝ))) := rfl
    have h2 : IK M hnorm hA y = I M y := rfl
    rw [h1, h2, Measure.map_apply hBm (measurableSet_singleton a)]
    congr 1
  simp_rw [e]
  exact hk.ennreal_toReal

theorem vzPol_sum (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ)) (sel : (Fin K → ℝ) → Fin K)
    (hsel_meas : Measurable sel) (hasel_meas : ∀ T', Measurable (asel T')) (n : ℕ)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) :
    ∑ a, (vzPol M asel sel n y {a}).toReal = 1 := by
  haveI := I_isProb M L hnorm hsmooth y hall
  have hBm : Measurable (fun ω => sel (fun b => ((asel n (fun c i => muHat M y c i ω) b : ℕ) : ℝ))) := by
    refine hsel_meas.comp (measurable_pi_lambda _ fun b => ?_)
    refine measurable_from_nat.comp ((measurable_pi_apply b).comp ((hasel_meas n).comp ?_))
    exact measurable_pi_lambda _ fun c => measurable_pi_lambda _ fun i =>
      measurable_muHat M L hnorm hsmooth y c i
  have := integral_comp_sel' (I M y) _ hBm (fun _ => (1 : ℝ))
  simp only [integral_const, probReal_univ, one_smul, mul_one] at this
  exact this.symm

/-- Propositions 6 and 7 for IRS.V-Zero (recursive form), with weak duality. -/
theorem prop67_vz [NeZero K] (M : NEFModel K) (L : ℝ)
    (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ)) (sel : (Fin K → ℝ) → Fin K)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hsel_meas : Measurable sel) (hasel_meas : ∀ T', Measurable (asel T'))
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (n : ℕ) :
    (∀ a, vzPol M asel sel (n + 1) y {a} =
        I M y {ω | sel (fun b => ((asel (n + 1) (fun c i => muHat M y c i ω) b : ℕ) : ℝ)) = a}) ∧
    WVZ M (n + 1) y - V M (vzPol M asel sel) (n + 1) y =
      ∑ a, (vzPol M asel sel (n + 1) y {a}).toReal *
          ∫ ω, ((allocSet K (n + 1)).sup' (allocSet_nonempty (n + 1))
                  (fun m => allocPayoff (fun b i => muHat M y b i ω) m) -
                (allocSet K n).sup' (allocSet_nonempty n)
                  (fun m => allocPayoff (fun b i => muHat M y b i ω)
                    (Function.update m a (m a + 1)))) ∂(I M y) +
      ∑ a, (vzPol M asel sel (n + 1) y {a}).toReal *
          ∫ r, (WVZ M n (Function.update y a (U (y a) r)) -
            V M (vzPol M asel sel) n (Function.update y a (U (y a) r))) ∂(predLaw M a (y a)) ∧
    V M (vzPol M asel sel) (n + 1) y ≤ WVZ M (n + 1) y := by
  have hpm := measurable_vzPol M L hnorm hsmooth asel sel hsel_meas hasel_meas
  have hp1 : ∀ n y, (∀ b, IsProperPrior M b (y b)) →
      ∑ a, (vzPol M asel sel n y {a}).toReal = 1 :=
    fun n y h => vzPol_sum M L hnorm hsmooth asel sel hsel_meas hasel_meas n y h
  refine ⟨fun a => vz_matching M L hnorm hsmooth asel sel hsel_meas hasel_meas n y a, ?_,
    V_le_WVZ M L hnorm hsmooth _ hpm hp1 (n + 1) y hall⟩
  rw [vz_decomp M L hnorm hsmooth _ hpm hp1 y hall n]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [Qa_eq_sup_update]
  rfl

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory Filter Topology
namespace InfoRelaxTS.Gap

variable {K : ℕ}

/-- Number of indices `< N` in `[m, m + k)` is at most `N`. -/
theorem sum_ind_le (m k N : ℕ) :
    ∑ i ∈ Finset.Ico m (m + k), (if i < N then (1 : ℝ) else 0) ≤ N := by
  rw [Finset.sum_boole]
  have : ((Finset.Ico m (m + k)).filter (fun i => i < N)) ⊆ Finset.range N := by
    intro i hi; simp only [Finset.mem_filter] at hi; simp [hi.2]
  have := Finset.card_le_card this
  simp only [Finset.card_range] at this
  exact_mod_cast this

/-- Lower bound on a block sum of a sequence eventually bounded below by `α`. -/
theorem block_lower (g : ℕ → ℝ) (α B : ℝ) (N : ℕ) (hB0 : 0 ≤ B) (hB : ∀ i, -B ≤ g i) (hαB : α ≤ B)
    (hα : ∀ i, N ≤ i → α ≤ g i) (m k : ℕ) :
    k * α - 2 * B * N ≤ ∑ i ∈ Finset.Ico m (m + k), g i := by
  have hpt : ∀ i ∈ Finset.Ico m (m + k), α - 2 * B * (if i < N then 1 else 0) ≤ g i := by
    intro i _
    split_ifs with h
    · linarith [hB i]
    · linarith [hα i (by omega)]
  have h1 := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
    show m + k - m = k by omega, nsmul_eq_mul] at h1
  have h2 := sum_ind_le m k N
  nlinarith

/-- Upper bound on a block sum of a sequence eventually bounded above by `β`. -/
theorem block_upper (g : ℕ → ℝ) (β B : ℝ) (N : ℕ) (hB0 : 0 ≤ B) (hB : ∀ i, g i ≤ B) (hβB : -B ≤ β)
    (hβ : ∀ i, N ≤ i → g i ≤ β) (m k : ℕ) :
    ∑ i ∈ Finset.Ico m (m + k), g i ≤ k * β + 2 * B * N := by
  have := block_lower (fun i => -g i) (-β) B N hB0 (fun i => by linarith [hB i]) (by linarith)
    (fun i hi => by linarith [hβ i hi]) m k
  rw [Finset.sum_neg_distrib] at this
  linarith

theorem sum_range_eq_Ico (g : ℕ → ℝ) (m k : ℕ) :
    ∑ i ∈ Finset.range (m + k), g i = ∑ i ∈ Finset.range m, g i + ∑ i ∈ Finset.Ico m (m + k), g i := by
  rw [Finset.sum_range_add_sum_Ico _ (by omega : m ≤ m + k)]

/-- Moving all pulls of arm `c` to arm `b`. -/
theorem payoff_move_all (f : Fin K → ℕ → ℝ) (n : Fin K → ℕ) (b c : Fin K) (hbc : b ≠ c) :
    allocPayoff f (Function.update (Function.update n c 0) b (n b + n c)) =
      allocPayoff f n + ∑ i ∈ Finset.Ico (n b) (n b + n c), f b i -
        ∑ i ∈ Finset.range (n c), f c i := by
  unfold allocPayoff
  set n' := Function.update (Function.update n c 0) b (n b + n c)
  have hb := Finset.add_sum_erase Finset.univ (fun a => ∑ i ∈ Finset.range (n' a), f a i)
    (Finset.mem_univ b)
  have hb' := Finset.add_sum_erase Finset.univ (fun a => ∑ i ∈ Finset.range (n a), f a i)
    (Finset.mem_univ b)
  have hcm : c ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ c⟩
  have hc := Finset.add_sum_erase (Finset.univ.erase b)
    (fun a => ∑ i ∈ Finset.range (n' a), f a i) hcm
  have hc' := Finset.add_sum_erase (Finset.univ.erase b)
    (fun a => ∑ i ∈ Finset.range (n a), f a i) hcm
  have hrest : ∑ a ∈ (Finset.univ.erase b).erase c, ∑ i ∈ Finset.range (n' a), f a i =
      ∑ a ∈ (Finset.univ.erase b).erase c, ∑ i ∈ Finset.range (n a), f a i := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hac : a ≠ c := Finset.ne_of_mem_erase ha
    have hab : a ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
    simp only [n', Function.update_of_ne hab, Function.update_of_ne hac]
  have hnb : n' b = n b + n c := by simp [n']
  have hnc : n' c = 0 := by simp [n', Function.update_of_ne hbc.symm]
  rw [hnb, sum_range_eq_Ico] at hb
  rw [hnc, Finset.range_zero, Finset.sum_empty] at hc
  linarith

theorem move_all_mem (T : ℕ) (n : Fin K → ℕ) (hn : n ∈ allocSet K T) (b c : Fin K) (hbc : b ≠ c) :
    Function.update (Function.update n c 0) b (n b + n c) ∈ allocSet K T := by
  rw [mem_allocSet] at hn ⊢
  set n' := Function.update (Function.update n c 0) b (n b + n c)
  have hb := Finset.add_sum_erase Finset.univ n' (Finset.mem_univ b)
  have hb' := Finset.add_sum_erase Finset.univ n (Finset.mem_univ b)
  have hcm : c ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ c⟩
  have hc := Finset.add_sum_erase (Finset.univ.erase b) n' hcm
  have hc' := Finset.add_sum_erase (Finset.univ.erase b) n hcm
  have hrest : ∑ a ∈ (Finset.univ.erase b).erase c, n' a =
      ∑ a ∈ (Finset.univ.erase b).erase c, n a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hac : a ≠ c := Finset.ne_of_mem_erase ha
    have hab : a ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
    simp only [n', Function.update_of_ne hab, Function.update_of_ne hac]
  have hnb : n' b = n b + n c := by simp [n']
  have hnc : n' c = 0 := by simp [n', Function.update_of_ne hbc.symm]
  omega

/-- Deterministic core of Proposition 1 (56): if the payoff sequences converge and arm `b` has the
strictly largest limit, then for every large horizon every optimal allocation gives `b` strictly
more pulls than any other arm. -/
theorem opt_alloc_eventually (f : Fin K → ℕ → ℝ) (w : Fin K → ℝ)
    (hf : ∀ a, Tendsto (f a) atTop (𝓝 (w a))) (b : Fin K) (hb : ∀ c, c ≠ b → w c < w b) :
    ∃ T0 : ℕ, ∀ T, T0 ≤ T → ∀ n ∈ allocSet K T,
      (∀ n' ∈ allocSet K T, allocPayoff f n' ≤ allocPayoff f n) → ∀ c, c ≠ b → n c < n b := by
  classical
  -- the gap and the eventual bounds
  obtain ⟨Δ, hΔ, hΔle⟩ : ∃ Δ : ℝ, 0 < Δ ∧ ∀ c, c ≠ b → w c + Δ ≤ w b := by
    by_cases hK : ∃ c, c ≠ b
    · set S := (Finset.univ.erase b).image (fun c => w b - w c)
      have hS : S.Nonempty := by
        obtain ⟨c, hc⟩ := hK
        exact ⟨w b - w c, Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩, rfl⟩⟩
      refine ⟨S.min' hS, ?_, fun c hc => ?_⟩
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (S.min'_mem hS)
        rw [← hxe]; linarith [hb x (Finset.ne_of_mem_erase hx)]
      · have := S.min'_le (w b - w c) (Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hc,
          Finset.mem_univ _⟩, rfl⟩)
        linarith
    · push Not at hK
      exact ⟨1, one_pos, fun c hc => absurd (hK c) hc⟩
  have hev : ∀ a, ∀ᶠ i in atTop, |f a i - w a| < Δ / 4 := by
    intro a
    have := (hf a).eventually (Metric.ball_mem_nhds (w a) (show (0 : ℝ) < Δ / 4 by positivity))
    filter_upwards [this] with i hi
    rwa [Real.dist_eq] at hi
  obtain ⟨N, hN⟩ := (eventually_all.mpr hev).exists_forall_of_atTop
  -- uniform bound
  have hbdd : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f a i| ≤ C := by
    intro a
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto (f a) (hf a))
    exact ⟨max C 0, le_max_right _ _, fun i => (hC (f a i) ⟨i, rfl⟩).trans (le_max_left _ _)⟩
  choose Cf hCf0 hCf using hbdd
  set B : ℝ := ∑ a, Cf a + ∑ a, |w a| + Δ with hBdef
  have hCB : ∀ a i, |f a i| ≤ B := by
    intro a i
    have h1 := Finset.single_le_sum (fun a _ => hCf0 a) (Finset.mem_univ a)
    have h2 : 0 ≤ ∑ a, |w a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    linarith [hCf a i]
  have hwB : ∀ a, |w a| ≤ B := by
    intro a
    have h1 := Finset.single_le_sum (fun a _ => abs_nonneg (w a)) (Finset.mem_univ a)
    have h2 : 0 ≤ ∑ a, Cf a := Finset.sum_nonneg fun a _ => hCf0 a
    linarith
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hwB b)
  set D : ℕ := ⌈8 * B * N / Δ⌉₊ with hD
  refine ⟨K * (D + 1), fun T hT n hn hopt => ?_⟩
  have hcD : ∀ c, c ≠ b → n c ≤ D := by
    intro c hc
    have hmove := hopt _ (move_all_mem T n hn b c (Ne.symm hc))
    rw [payoff_move_all f n b c (Ne.symm hc)] at hmove
    have hlow := block_lower (f b) (w b - Δ / 4) B N hB0
      (fun i => by linarith [abs_le.mp (hCB b i)])
      (by linarith [abs_le.mp (hwB b)]) (fun i hi => by
        have := hN i hi b; rw [abs_lt] at this; linarith) (n b) (n c)
    have hup := block_upper (f c) (w c + Δ / 4) B N hB0
      (fun i => by linarith [abs_le.mp (hCB c i)])
      (by linarith [abs_le.mp (hwB c)]) (fun i hi => by
        have := hN i hi c; rw [abs_lt] at this; linarith) 0 (n c)
    rw [zero_add, ← Finset.range_eq_Ico] at hup
    have hgap : Δ / 2 ≤ (w b - Δ / 4) - (w c + Δ / 4) := by have := hΔle c hc; linarith
    have hnc : (n c : ℝ) * (Δ / 2) ≤ 4 * B * N := by
      have h0 : (0 : ℝ) ≤ n c := Nat.cast_nonneg _
      nlinarith
    have hle : (n c : ℝ) ≤ 8 * B * N / Δ := by
      rw [le_div_iff₀ hΔ]; linarith
    exact_mod_cast hle.trans (Nat.le_ceil _)
  have hsum : ∑ a, n a = T := (mem_allocSet T n).mp hn
  have hsplit := Finset.add_sum_erase Finset.univ n (Finset.mem_univ b)
  have hrest : ∑ a ∈ Finset.univ.erase b, n a ≤ (Finset.univ.erase b).card * D := by
    have := Finset.sum_le_card_nsmul (Finset.univ.erase b) n D
      (fun a ha => hcD a (Finset.ne_of_mem_erase ha))
    simpa using this
  rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin] at hrest
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact b.elim0)
  intro c hc
  have h1 := hcD c hc
  have h2 : (K - 1) * D + D + 1 ≤ K * (D + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring_nf; omega
  nlinarith

/-- Proposition 1 (56): the action distribution of IRS.V-Zero converges to that of Thompson
sampling as the horizon grows, provided the mean rewards of distinct arms differ almost surely. -/
theorem vz_action_tendsto [NeZero K] (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L) (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ))
    (sel : (Fin K → ℝ) → Fin K) (hsel : IsArgmaxSel sel) (hsel_meas : Measurable sel)
    (hasel : IsOptAllocSel asel) (hasel_meas : ∀ T', Measurable (asel T'))
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (hties : ∀ᵐ θ ∂(priorLaw M y), ∀ i j, i ≠ j → mu M i (θ i) ≠ mu M j (θ j)) (a : Fin K) :
    Tendsto (fun T => (vzPol M asel sel T y {a}).toReal) atTop
      (𝓝 ((tsPol M sel 1 y {a}).toReal)) := by
  haveI := I_isProb M L hnorm hsmooth y hall
  have hθm : Measurable (fun ω : Outcome K => fun b => (ω b).1) :=
    measurable_pi_lambda _ fun b => measurable_fst.comp (measurable_pi_apply b)
  have hmuθ : Measurable (fun θ : Fin K → ℝ => sel fun b => mu M b (θ b)) :=
    hsel_meas.comp (measurable_pi_lambda _ fun b =>
      (measurable_mu M L hnorm hsmooth b).comp (measurable_pi_apply b))
  set A : Outcome K → Fin K := fun ω => sel fun b => mu M b (ω b).1 with hA
  have hAm : Measurable A := hmuθ.comp hθm
  set AT : ℕ → Outcome K → Fin K := fun T ω =>
    sel fun b => ((asel T (fun c i => muHat M y c i ω) b : ℕ) : ℝ) with hAT
  have hATm : ∀ T, Measurable (AT T) := fun T =>
    hsel_meas.comp (measurable_pi_lambda _ fun b =>
      measurable_from_nat.comp ((measurable_pi_apply b).comp ((hasel_meas T).comp
        (measurable_pi_lambda _ fun c => measurable_pi_lambda _ fun i =>
          measurable_muHat M L hnorm hsmooth y c i))))
  have hS : MeasurableSet {ω | A ω = a} := hAm (measurableSet_singleton a)
  have hST : ∀ T, MeasurableSet {ω | AT T ω = a} := fun T => hATm T (measurableSet_singleton a)
  have hlhs : ∀ T, (vzPol M asel sel T y {a}).toReal =
      ∫ ω, {ω | AT T ω = a}.indicator 1 ω ∂(I M y) := by
    intro T
    rw [integral_indicator_one (hST T)]
    have : vzPol M asel sel T y = (I M y).map (AT T) := rfl
    rw [this, Measure.map_apply (hATm T) (measurableSet_singleton a)]
    rfl
  have hrhs : (tsPol M sel 1 y {a}).toReal = ∫ ω, {ω | A ω = a}.indicator 1 ω ∂(I M y) := by
    rw [integral_indicator_one hS]
    have : tsPol M sel 1 y = (priorLaw M y).map (fun θ => sel fun b => mu M b (θ b)) := rfl
    rw [this, Measure.map_apply hmuθ (measurableSet_singleton a),
      ← I_map_theta M L hnorm hsmooth y hall, Measure.map_apply hθm (hmuθ (measurableSet_singleton a))]
    rfl
  simp_rw [hlhs]
  rw [hrhs]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun T => (measurable_const.indicator (hST T)).aestronglyMeasurable) (integrable_const 1)
    (fun T => Eventually.of_forall fun ω => ?_) ?_
  · simp only [Set.indicator, Pi.one_apply]
    split_ifs <;> simp
  · have hconv : ∀ b, ∀ᵐ ω ∂(I M y), Tendsto (fun n => muHat M y b n ω) atTop (𝓝 (mu M b (ω b).1)) :=
      fun b => muHat_tendsto M L hnorm hsmooth y hall b
    rw [← ae_all_iff] at hconv
    have hties' : ∀ᵐ ω ∂(I M y), ∀ i j, i ≠ j → mu M i (ω i).1 ≠ mu M j (ω j).1 := by
      rw [← I_map_theta M L hnorm hsmooth y hall] at hties
      exact ae_of_ae_map hθm.aemeasurable hties
    filter_upwards [hconv, hties'] with ω hω hn
    set bω := A ω
    have hstrict : ∀ c, c ≠ bω → mu M c (ω c).1 < mu M bω (ω bω).1 := fun c hc =>
      lt_of_le_of_ne (hsel (fun b => mu M b (ω b).1) c) (hn c bω hc)
    obtain ⟨T0, hT0⟩ := opt_alloc_eventually (fun c i => muHat M y c i ω)
      (fun c => mu M c (ω c).1) hω bω hstrict
    have hev : ∀ᶠ T in atTop, AT T ω = bω := by
      filter_upwards [eventually_ge_atTop T0] with T hT
      obtain ⟨hmem, hopt⟩ := hasel T (fun c i => muHat M y c i ω)
      have hlt := hT0 T hT _ hmem hopt
      by_contra hne
      have h1 := hlt (AT T ω) hne
      have h2 : ((asel T (fun c i => muHat M y c i ω) bω : ℕ) : ℝ) ≤
          ((asel T (fun c i => muHat M y c i ω) (AT T ω) : ℕ) : ℝ) :=
        hsel (fun b => ((asel T (fun c i => muHat M y c i ω) b : ℕ) : ℝ)) bω
      have h3 : ((asel T (fun c i => muHat M y c i ω) (AT T ω) : ℕ) : ℝ) <
          ((asel T (fun c i => muHat M y c i ω) bω : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with T hT
    simp only [Set.indicator, Set.mem_ofPred_eq, hT, bω]
    split_ifs <;> simp

end InfoRelaxTS.Gap


open InfoRelaxTS.Gap in
theorem solution {K : ℕ} [NeZero K] (M : NEFModel K) (L : ℝ)
    (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ)) (sel : (Fin K → ℝ) → Fin K)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hsel : IsArgmaxSel sel) (hsel_meas : Measurable sel)
    (hasel : IsOptAllocSel asel) (hasel_meas : ∀ T', Measurable (asel T'))
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (hties : ∀ᵐ θ ∂(priorLaw M y), ∀ i j, i ≠ j → mu M i (θ i) ≠ mu M j (θ j)) (a : Fin K) :
    Filter.Tendsto (fun T => (vzPol M asel sel T y {a}).toReal) Filter.atTop
      (nhds ((tsPol M sel 1 y {a}).toReal)) :=
  InfoRelaxTS.Gap.vz_action_tendsto M L hnorm hsmooth asel sel hsel hsel_meas hasel hasel_meas y hall hties a
