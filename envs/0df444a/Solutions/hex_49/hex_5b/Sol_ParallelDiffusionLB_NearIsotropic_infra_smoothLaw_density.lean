-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.infra_smoothLaw_density
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:56:00.684235+00:00
-- url     : https://prove2.me/submissions/80dde3c7-5f16-47b2-8e76-122544a31d09

import Definitions.hex_71.hex_f7.Def_ParallelDiffusionLB_NearIsotropic_Gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

lemma F2_gd_eq {d : ℕ} (τ : ℝ) (x : E d) :
    gaussianDensity d τ x = (Real.sqrt (2 * Real.pi) * τ) ^ (-(d : ℤ)) *
      Real.exp (-(1 / (2 * τ ^ 2)) * ‖x‖ ^ 2) := by
  unfold gaussianDensity; congr 2; ring

lemma F2_gd_nonneg {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : E d) : 0 ≤ gaussianDensity d τ x := by
  unfold gaussianDensity; positivity

lemma F2_gd_integrable {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : E d) :
    Integrable (fun x : E d => gaussianDensity d τ (x - y)) := by
  have hb : 0 < 1 / (2 * τ ^ 2) := by positivity
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E d)
    (b := ((1 / (2 * τ ^ 2) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; exact hb) 0 0
  have h2 : Integrable (fun v : E d => Real.exp (-(1 / (2 * τ ^ 2)) * ‖v‖ ^ 2)) := by
    refine h.norm.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    simp [← Complex.ofReal_pow]
  have h3 := (h2.const_mul ((Real.sqrt (2 * Real.pi) * τ) ^ (-(d : ℤ)))).comp_sub_right y
  refine h3.congr (Filter.Eventually.of_forall fun v => ?_)
  simp [F2_gd_eq]

lemma F2_gd_charFun {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (y t : E d) :
    ∫ x : E d, ((gaussianDensity d τ (x - y) : ℝ) : ℂ) * Complex.exp (⟪x, t⟫ * Complex.I) =
      Complex.exp (⟪y, t⟫ * Complex.I) * Complex.exp (-(τ ^ 2 * ‖t‖ ^ 2) / 2) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt (2 * Real.pi) * τ := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; positivity
  rw [← integral_add_right_eq_self (μ := (volume : Measure (E d))) _ y]
  have hfun : (fun x : E d => ((gaussianDensity d τ (x + y - y) : ℝ) : ℂ) *
      Complex.exp (⟪x + y, t⟫ * Complex.I)) = fun x =>
      ((a ^ (-(d : ℤ)) : ℝ) : ℂ) * Complex.exp (⟪y, t⟫ * Complex.I) *
        Complex.exp (-((1 / (2 * τ ^ 2) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * ⟪t, x⟫) := by
    funext x
    rw [add_sub_cancel_right, F2_gd_eq, inner_add_left, real_inner_comm t x, ← ha]
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [hfun, integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (by rw [Complex.ofReal_re]; positivity), finrank_euclideanSpace_fin]
  have hb : (Real.pi : ℂ) / ((1 / (2 * τ ^ 2) : ℝ) : ℂ) = ((a ^ 2 : ℝ) : ℂ) := by
    rw [ha, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast; field_simp
  have hp : ((a ^ 2 : ℝ) : ℂ) ^ ((d : ℂ) / 2) = ((a ^ d : ℝ) : ℂ) := by
    rw [show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast a d, ← Real.rpow_mul hapos.le]
    congr 1; ring
  rw [hb, hp]
  have hc : ((a ^ (-(d : ℤ)) : ℝ) : ℂ) * ((a ^ d : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    simp
  have hI : Complex.I ^ 2 * (‖t‖ : ℂ) ^ 2 / (4 * ((1 / (2 * τ ^ 2) : ℝ) : ℂ)) =
      -((τ : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2) / 2 := by
    rw [Complex.I_sq]; push_cast; field_simp; ring
  rw [hI]
  linear_combination (Complex.exp (⟪y, t⟫ * Complex.I) * Complex.exp (-((τ : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2) / 2)) * hc

lemma F2_gauss_map_eq {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (y : E d) :
    (stdGaussian (E d)).map (fun z => y + τ • z) =
      volume.withDensity (fun x => ENNReal.ofReal (gaussianDensity d τ (x - y))) := by
  have : IsFiniteMeasure ((stdGaussian (E d)).map (fun z => y + τ • z)) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (volume.withDensity
      (fun x : E d => ENNReal.ofReal (gaussianDensity d τ (x - y)))) :=
    isFiniteMeasure_withDensity_ofReal (F2_gd_integrable hτ y).2
  have hmeas : Measurable (fun x : E d => gaussianDensity d τ (x - y)) := by
    unfold gaussianDensity; fun_prop
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (F2_gd_nonneg hτ _), Complex.real_smul]
  rw [F2_gd_charFun hτ]
  simp_rw [inner_add_left, inner_smul_left, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_const_mul]
  congr 1
  have := charFun_stdGaussian (E := E d) (τ • t)
  rw [charFun_apply] at this
  simp_rw [inner_smul_right] at this
  simp only [RCLike.conj_to_real]
  rw [this, norm_smul, Real.norm_eq_abs]
  congr 1
  have : ((|τ| : ℝ) : ℂ) ^ 2 = (τ : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring
  push_cast
  rw [mul_pow, this]

lemma F2_smoothDensity_uniform {d : ℕ} (C : Finset (E d)) (τ : ℝ) (x : E d) :
    smoothDensity (uniformFinset C) τ x =
      (C.card : ℝ)⁻¹ * ∑ c ∈ C, gaussianDensity d τ (x - c) := by
  unfold smoothDensity uniformFinset
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, ENNReal.toReal_inv]
  · intro c _; exact integrable_dirac (by simp)

theorem F2_density_main {d : ℕ} (C : Finset (E d)) (τ : ℝ) (hτ : 0 < τ) :
    smoothLaw (uniformFinset C) τ =
      volume.withDensity (fun x => ENNReal.ofReal (smoothDensity (uniformFinset C) τ x)) ∧
    ∀ x, smoothDensity (uniformFinset C) τ x =
      (C.card : ℝ)⁻¹ * ∑ c ∈ C, gaussianDensity d τ (x - c) := by
  refine ⟨?_, F2_smoothDensity_uniform C τ⟩
  ext s hs
  rw [withDensity_apply _ hs]
  simp_rw [F2_smoothDensity_uniform]
  have hg : Measurable (fun p : E d × E d => p.1 + τ • p.2) := by fun_prop
  unfold smoothLaw
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs)]
  unfold uniformFinset
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac]
  have hc : ∀ c : E d, (stdGaussian (E d)) (Prod.mk c ⁻¹' ((fun p : E d × E d => p.1 + τ • p.2) ⁻¹' s))
      = ∫⁻ x in s, ENNReal.ofReal (gaussianDensity d τ (x - c)) := by
    intro c
    rw [← withDensity_apply _ hs, ← F2_gauss_map_eq hτ c, Measure.map_apply (by fun_prop) hs]
    rfl
  simp_rw [hc]
  rcases C.eq_empty_or_nonempty with h | h
  · simp [h]
  have hpos : (0 : ℝ) < C.card := by exact_mod_cast h.card_pos
  have : ∀ x, ENNReal.ofReal ((C.card : ℝ)⁻¹ * ∑ c ∈ C, gaussianDensity d τ (x - c)) =
      (C.card : ℝ≥0∞)⁻¹ * ∑ c ∈ C, ENNReal.ofReal (gaussianDensity d τ (x - c)) := by
    intro x
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
      (fun c _ => F2_gd_nonneg hτ _), ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
  simp_rw [this]
  rw [lintegral_const_mul _ (by
    exact Finset.measurable_sum _ (fun c _ => by unfold gaussianDensity; fun_prop)),
    lintegral_finsetSum _ (fun c _ => by unfold gaussianDensity; fun_prop)]
  rfl

theorem solution {d : ℕ} (C : Finset (E d)) (τ : ℝ) (hτ : 0 < τ) :
    smoothLaw (uniformFinset C) τ =
      volume.withDensity (fun x => ENNReal.ofReal (smoothDensity (uniformFinset C) τ x)) ∧
    ∀ x, smoothDensity (uniformFinset C) τ x =
      (C.card : ℝ)⁻¹ * ∑ c ∈ C, gaussianDensity d τ (x - c) :=
  F2_density_main C τ hτ
