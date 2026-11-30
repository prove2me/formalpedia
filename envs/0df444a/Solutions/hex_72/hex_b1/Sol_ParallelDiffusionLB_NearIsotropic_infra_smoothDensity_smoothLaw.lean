-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.infra_smoothDensity_smoothLaw
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:36:45.189253+00:00
-- url     : https://prove2.me/submissions/61798f8f-9468-4f2e-8f05-e2f09f9b97a2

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

lemma F2_gd_le {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (x : E d) :
    gaussianDensity d τ x ≤ (Real.sqrt (2 * Real.pi) * τ) ^ (-(d : ℤ)) := by
  unfold gaussianDensity
  have h1 : Real.exp (-‖x‖ ^ 2 / (2 * τ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x‖]) (by positivity)
  have h2 : 0 ≤ (Real.sqrt (2 * Real.pi) * τ) ^ (-(d : ℤ)) := by positivity
  nlinarith

lemma F2_gd_cont {d : ℕ} (τ : ℝ) : Continuous (gaussianDensity d τ) := by
  unfold gaussianDensity; fun_prop

lemma F2_smoothDensity_cont {d : ℕ} (ν : Measure (E d)) [IsFiniteMeasure ν] {σ : ℝ} (hσ : 0 < σ) :
    Continuous (smoothDensity ν σ) := by
  have hF : ∀ y : E d, Continuous (fun x : E d => gaussianDensity d σ (x - y)) :=
    fun y => (F2_gd_cont σ).comp (continuous_id.sub continuous_const)
  have := continuous_of_dominated (μ := ν) (F := fun (x y : E d) => gaussianDensity d σ (x - y))
    (bound := fun _ => (Real.sqrt (2 * Real.pi) * σ) ^ (-(d : ℤ)))
    (fun x => ((F2_gd_cont σ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (F2_gd_nonneg hσ _)]; exact F2_gd_le hσ _)
    (integrable_const _) (Filter.Eventually.of_forall fun y => hF y)
  exact this

lemma F2_smoothDensity_nonneg {d : ℕ} (ν : Measure (E d)) {σ : ℝ} (hσ : 0 < σ) (x : E d) :
    0 ≤ smoothDensity ν σ x :=
  integral_nonneg fun _ => F2_gd_nonneg hσ _

lemma F2_density_gen {d : ℕ} (ν : Measure (E d)) [IsFiniteMeasure ν] {σ : ℝ} (hσ : 0 < σ) :
    smoothLaw ν σ = volume.withDensity (fun x => ENNReal.ofReal (smoothDensity ν σ x)) := by
  ext s hs
  rw [withDensity_apply _ hs]
  have hg : Measurable (fun p : E d × E d => p.1 + σ • p.2) := by fun_prop
  unfold smoothLaw
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs)]
  have hc : ∀ c : E d, (stdGaussian (E d)) (Prod.mk c ⁻¹' ((fun p : E d × E d => p.1 + σ • p.2) ⁻¹' s))
      = ∫⁻ x in s, ENNReal.ofReal (gaussianDensity d σ (x - c)) := by
    intro c
    rw [← withDensity_apply _ hs, ← F2_gauss_map_eq hσ c, Measure.map_apply (by fun_prop) hs]
    rfl
  simp_rw [hc]
  have hm : Measurable (Function.uncurry fun (c x : E d) => ENNReal.ofReal (gaussianDensity d σ (x - c))) := by
    unfold gaussianDensity; fun_prop
  rw [lintegral_lintegral_swap (μ := ν) (ν := volume.restrict s) hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  unfold smoothDensity
  rw [ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.mono' (integrable_const ((Real.sqrt (2 * Real.pi) * σ) ^ (-(d : ℤ)))) ?_
      (Filter.Eventually.of_forall fun y => ?_)
    · exact ((F2_gd_cont σ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (F2_gd_nonneg hσ _)]; exact F2_gd_le hσ _
  · exact Filter.Eventually.of_forall fun _ => F2_gd_nonneg hσ _
lemma F2_smoothLaw_eq_conv {d : ℕ} (μ : Measure (E d)) [SFinite μ] (τ : ℝ) :
    smoothLaw μ τ = (μ.prod ((stdGaussian (E d)).map (fun z => τ • z))).map (fun p => p.1 + p.2) := by
  unfold smoothLaw
  have h := Measure.map_prod_map μ (stdGaussian (E d)) (f := id) (g := fun z : E d => τ • z)
    measurable_id (by fun_prop)
  rw [Measure.map_id] at h
  rw [h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

instance F2_isProb_smoothLaw {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ] (τ : ℝ) :
    IsProbabilityMeasure (smoothLaw μ τ) := by
  unfold smoothLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma F2_charFun_smoothLaw {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ] (τ : ℝ) (t : E d) :
    charFun (smoothLaw μ τ) t = charFun μ t * Complex.exp (-(τ ^ 2 * ‖t‖ ^ 2) / 2) := by
  have : IsProbabilityMeasure ((stdGaussian (E d)).map (fun z => τ • z)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  rw [F2_smoothLaw_eq_conv, charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_map_smul,
    charFun_stdGaussian]
  congr 2
  rw [norm_smul, Real.norm_eq_abs]
  have : ((|τ| : ℝ) : ℂ) ^ 2 = (τ : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring
  push_cast
  rw [mul_pow, this]

theorem F2_semigroup {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (γ σ : ℝ) :
    smoothLaw (smoothLaw μ γ) σ = smoothLaw μ (Real.sqrt (γ ^ 2 + σ ^ 2)) := by
  apply Measure.ext_of_charFun
  ext t
  rw [F2_charFun_smoothLaw, F2_charFun_smoothLaw, F2_charFun_smoothLaw, mul_assoc,
    ← Complex.exp_add]
  congr 2
  have h2 : ((Real.sqrt (γ ^ 2 + σ ^ 2) : ℝ) : ℂ) ^ 2 = (γ : ℂ) ^ 2 + (σ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [h2]; ring

lemma F2_prob_case {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (γ σ : ℝ) (hσ : 0 < σ) (x : E d) :
    smoothDensity (smoothLaw μ γ) σ x = smoothDensity μ (Real.sqrt (γ ^ 2 + σ ^ 2)) x := by
  have hτ : 0 < Real.sqrt (γ ^ 2 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h := F2_semigroup μ γ σ
  rw [F2_density_gen _ hσ, F2_density_gen _ hτ] at h
  have h1 := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.continuous_ofReal.comp (F2_smoothDensity_cont (smoothLaw μ γ) hσ)).measurable.aemeasurable
    (ENNReal.continuous_ofReal.comp (F2_smoothDensity_cont μ hτ)).measurable.aemeasurable).1 h
  · have hc := (Continuous.ae_eq_iff_eq volume
      (ENNReal.continuous_ofReal.comp (F2_smoothDensity_cont (smoothLaw μ γ) hσ))
      (ENNReal.continuous_ofReal.comp (F2_smoothDensity_cont μ hτ))).1 h1
    have := congrFun hc x
    simp only [Function.comp_apply] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (F2_smoothDensity_nonneg _ hσ x)
      (F2_smoothDensity_nonneg _ hτ x)).1 this

theorem F2_dens_main {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ]
    (γ σ : ℝ) (hγ : 0 ≤ γ) (hσ : 0 < σ) (x : E d) :
    smoothDensity (smoothLaw μ γ) σ x = smoothDensity μ (Real.sqrt (γ ^ 2 + σ ^ 2)) x := by
  rcases eq_zero_or_neZero μ with h0 | h0
  · subst h0; simp [smoothLaw, smoothDensity]
  set c := μ Set.univ with hc
  have hc0 : c ≠ 0 := by simp [hc, NeZero.ne]
  have hct : c ≠ ⊤ := measure_ne_top _ _
  set μ' := c⁻¹ • μ with hμ'
  have : IsProbabilityMeasure μ' := ⟨by
    rw [hμ', Measure.smul_apply, smul_eq_mul, ← hc, ENNReal.inv_mul_cancel hc0 hct]⟩
  have hμ : μ = c • μ' := by
    rw [hμ', smul_smul, ENNReal.mul_inv_cancel hc0 hct, one_smul]
  have hlaw : ∀ τ : ℝ, smoothLaw μ τ = c • smoothLaw μ' τ := by
    intro τ
    unfold smoothLaw
    rw [hμ, Measure.prod_smul_left, Measure.map_smul]
  have hdens : ∀ (ν : Measure (E d)) (τ : ℝ) (y : E d), smoothDensity (c • ν) τ y =
      c.toReal * smoothDensity ν τ y := by
    intro ν τ y; unfold smoothDensity; rw [integral_smul_measure, smul_eq_mul]
  rw [hlaw, hdens, F2_prob_case μ' γ σ hσ x, hμ, hdens]

theorem solution {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ]
    (γ σ : ℝ) (hγ : 0 ≤ γ) (hσ : 0 < σ) (x : E d) :
    smoothDensity (smoothLaw μ γ) σ x = smoothDensity μ (Real.sqrt (γ ^ 2 + σ ^ 2)) x :=
  F2_dens_main μ γ σ hγ hσ x
