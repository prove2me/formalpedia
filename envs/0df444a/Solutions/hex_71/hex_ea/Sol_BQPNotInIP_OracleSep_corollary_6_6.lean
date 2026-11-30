-- Prove2me | solution 1 for BQPNotInIP.OracleSep.corollary_6_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:43:02.325516+00:00
-- url     : https://prove2.me/submissions/335848e6-d1f6-4fce-a72f-da6e927c3c08

import Theorems.hex_2f.hex_34.Thm_BQPNotInIP_OracleSep_theorem_6_4
open MeasureTheory ProbabilityTheory Filter Topology
set_option autoImplicit false
namespace BQPNotInIP.OracleSep.H64
open BQPNotInIP.OracleSep
lemma measurable_sign' : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    funext r; rfl
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
lemma measurable_signs {m : ℕ} : Measurable (signs : RVec m → RVec m) :=
  measurable_pi_lambda _ fun i => measurable_sign'.comp (measurable_pi_apply i)
lemma abs_sign_le (t : ℝ) : |Real.sign t| ≤ 1 := by
  unfold Real.sign; split_ifs <;> norm_num
lemma signs_mem_cube {m : ℕ} (x : RVec m) : signs x ∈ cube m := fun i => abs_sign_le _
lemma cube_eq {m : ℕ} : cube m = Set.univ.pi fun _ : Fin m => Set.Icc (-1:ℝ) 1 := by
  ext x; simp only [cube, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
lemma isCompact_cube {m : ℕ} : IsCompact (cube m) := by
  rw [cube_eq]; exact isCompact_univ_pi fun _ => isCompact_Icc
lemma convex_cube {m : ℕ} : Convex ℝ (cube m) := by
  rw [cube_eq]; exact convex_pi fun _ _ => convex_Icc _ _
lemma bound_on_cube {m : ℕ} (F : RVec m → ℝ) (hF : Continuous F) :
    ∃ C : ℝ, ∀ x ∈ cube m, |F x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_cube.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩
lemma integrable_F_signs {m : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (F : RVec m → ℝ) (hF : Continuous F) {g : α → RVec m}
    (hg : Measurable g) : Integrable (fun z => F (signs (g z))) μ := by
  obtain ⟨C, hC⟩ := bound_on_cube F hF
  refine Integrable.of_bound ?_ C (Filter.Eventually.of_forall fun z => ?_)
  · exact (hF.measurable.comp (measurable_signs.comp hg)).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using hC _ (signs_mem_cube _)
lemma fderiv_norm_le {m : ℕ} (F : RVec m → ℝ) (x : RVec m) :
    ‖fderiv ℝ F x‖ ≤ gradientL1 F x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _) ?_
  intro v
  have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : RVec m) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, Real.norm_eq_abs]
  calc |∑ i, v i * (fderiv ℝ F x) (Pi.single i 1)|
      ≤ ∑ i, |v i * (fderiv ℝ F x) (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖∑ j, v j • (Pi.single j (1:ℝ) : RVec m)‖ * |coordDeriv F i x| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, ← hv]
        exact mul_le_mul_of_nonneg_right (by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (abs_nonneg _)
    _ = gradientL1 F x * ‖∑ j, v j • (Pi.single j (1:ℝ) : RVec m)‖ := by
        rw [gradientL1, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
lemma L_nonneg {m : ℕ} (F : RVec m → ℝ) (L : ℝ)
    (hgrad : ∀ x ∈ cube m, gradientL1 F x ≤ L) : 0 ≤ L :=
  le_trans (Finset.sum_nonneg fun i _ => abs_nonneg _)
    (hgrad 0 (fun i => by simp))
lemma F_sub_le {m : ℕ} (F : RVec m → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (L : ℝ)
    (hgrad : ∀ x ∈ cube m, gradientL1 F x ≤ L) {u v : RVec m}
    (hu : u ∈ cube m) (hv : v ∈ cube m) : |F u - F v| ≤ 2 * L := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have h := convex_cube.norm_image_sub_le_of_norm_fderiv_le (f := F) (C := L)
    (fun x _ => hd x) (fun x hx => (fderiv_norm_le F x).trans (hgrad x hx)) hv hu
  have hn : ‖u - v‖ ≤ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    have h1 := hu i; have h2 := hv i
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hL := L_nonneg F L hgrad
  rw [Real.norm_eq_abs] at h
  nlinarith
lemma gaussian_coord {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (i : Fin m) :
    (gaussian m cov).map (fun x => x i) = gaussianReal 0 (cov i i).toNNReal := by
  unfold gaussian
  rw [Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  have := (measurePreserving_eval_multivariateGaussian (μ := 0) hcov (i := i)).map_eq
  convert this using 2 <;> first | rfl | simp
instance {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) : IsProbabilityMeasure (gaussian m cov) := by
  unfold gaussian
  exact Measure.isProbabilityMeasure_map (by fun_prop)
instance {m : ℕ} (c1 c2 : Matrix (Fin m) (Fin m) ℝ) :
    IsProbabilityMeasure (gaussianPair c1 c2) := by
  unfold gaussianPair; infer_instance
lemma gaussianReal_comb (α β : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => α * p.1 + β * p.2) =
      gaussianReal 0 (NNReal.mk (α^2) (sq_nonneg α) * 1 + NNReal.mk (β^2) (sq_nonneg β) * 1) := by
  have h1 : (fun p : ℝ × ℝ => α * p.1 + β * p.2) =
      (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (α * ·) (β * ·) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero]
  have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
    (v₁ := NNReal.mk (α^2) (sq_nonneg α) * 1) (v₂ := NNReal.mk (β^2) (sq_nonneg β) * 1)
  rw [add_zero] at this
  exact this
lemma interp_coord_law {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (τ : ℝ) (hτ : 0 ≤ τ ∧ τ ≤ 1) (i : Fin m) :
    (gaussianPair 1 cov).map (fun z => interpolate τ z i) = gaussianReal 0 1 := by
  have hpair : (gaussianPair 1 cov).map (fun z : RVec m × RVec m => (z.1 i, z.2 i)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    unfold gaussianPair
    rw [show (fun z : RVec m × RVec m => (z.1 i, z.2 i)) = Prod.map (fun x => x i) (fun x => x i)
      from rfl, ← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i),
      gaussian_coord _ Matrix.PosSemidef.one, gaussian_coord _ hcov, hdiag]
    simp
  have h2 : (fun z : RVec m × RVec m => interpolate τ z i) =
      (fun p : ℝ × ℝ => Real.sqrt τ * p.1 + Real.sqrt (1 - τ) * p.2) ∘
        (fun z : RVec m × RVec m => (z.1 i, z.2 i)) := by
    funext z; simp [interpolate]
  rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), hpair, gaussianReal_comb]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one]
  rw [Real.sq_sqrt hτ.1, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - τ)]
  ring
lemma interpolate_measurable {m : ℕ} (τ : ℝ) :
    Measurable (fun z : RVec m × RVec m => interpolate τ z) := by
  unfold interpolate; fun_prop
lemma gauss_tail_ge (c : ℝ) (hc : 0 ≤ c) :
    (gaussianReal 0 1).real {x | c ≤ x} ≤ Real.exp (-c^2/2) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := c) c hc
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c)
  rw [mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1) (by simp)] at h
  simp only [id] at h
  calc _ ≤ _ := h
    _ = Real.exp (-c^2/2) := by rw [← Real.exp_add]; congr 1; push_cast; ring
lemma gauss_tail_le (c : ℝ) (hc : 0 ≤ c) :
    (gaussianReal 0 1).real {x | x ≤ -c} ≤ Real.exp (-c^2/2) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x => -x) (t := c) c hc
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c))
  rw [mgf_gaussianReal (p := gaussianReal 0 1) (X := fun x => -x) (μ := 0) (v := 1)
    (by simpa using gaussianReal_map_neg (μ := (0:ℝ)) (v := 1))] at h
  have hs : {x : ℝ | c ≤ -x} = {x | x ≤ -c} := by ext x; simp; constructor <;> intro h <;> linarith
  rw [hs] at h
  calc _ ≤ _ := h
    _ = Real.exp (-c^2/2) := by rw [← Real.exp_add]; congr 1; push_cast; ring
lemma mvg_comb {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef) (α β : ℝ) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) cov).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) cov)).map
        (fun p => α • p.1 + β • p.2) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) cov).map
        (fun x => Real.sqrt (α^2 + β^2) • x) := by
  set ν' := multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) cov
  have h1 : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => α • p.1 + β • p.2) =
      (fun p => p.1 + p.2) ∘ Prod.map (α • ·) (β • ·) := rfl
  haveI : IsProbabilityMeasure (ν'.map (α • ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  haveI : IsProbabilityMeasure (ν'.map (β • ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_map_smul, charFun_map_smul,
    charFun_map_smul, charFun_multivariateGaussian hcov, charFun_multivariateGaussian hcov,
    charFun_multivariateGaussian hcov, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hs : Real.sqrt (α^2 + β^2) ^ 2 = α^2 + β^2 := Real.sq_sqrt (by positivity)
  simp only [PiLp.smul_apply, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  push_cast
  have hs' : ((Real.sqrt (α^2 + β^2) : ℝ) : ℂ) * (Real.sqrt (α^2 + β^2) : ℂ) = α^2 + β^2 := by
    rw [← Complex.ofReal_mul, ← sq, hs]; push_cast; ring
  linear_combination ((1:ℂ)/2 * ((dotProduct (WithLp.ofLp x) (cov.mulVec (WithLp.ofLp x)) : ℝ) : ℂ)) * hs'
lemma gauss_comb {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef) (α β : ℝ) :
    ((gaussian m cov).prod (gaussian m cov)).map (fun p => α • p.1 + β • p.2) =
      (gaussian m cov).map (fun x => Real.sqrt (α^2 + β^2) • x) := by
  unfold gaussian
  set e := (fun x : EuclideanSpace ℝ (Fin m) => fun i => x i) with he_def
  have he : Measurable e := by fun_prop
  rw [Measure.map_prod_map _ _ he he, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) he]
  have h2 : ((fun p : RVec m × RVec m => α • p.1 + β • p.2) ∘ Prod.map e e) =
      e ∘ (fun p => α • p.1 + β • p.2) := by
    funext p; funext i; simp [e]
  have h3 : ((fun x : RVec m => Real.sqrt (α^2 + β^2) • x) ∘ e) =
      e ∘ (fun x => Real.sqrt (α^2 + β^2) • x) := by
    funext x; funext i; simp [e]
  rw [h2, h3, ← Measure.map_map he (by fun_prop), ← Measure.map_map he (by fun_prop),
    mvg_comb cov hcov]
lemma int_Ioi_mul_exp : ∫ u in Set.Ioi (0:ℝ), u * Real.exp (-(1/2) * u^2) = 1 := by
  have hd : ∀ x ∈ Set.Ici (0:ℝ), HasDerivAt (fun u : ℝ => -Real.exp (-(1/2) * u^2))
      (x * Real.exp (-(1/2) * x^2)) x := by
    intro x _
    have := (((hasDerivAt_pow 2 x).const_mul (-(1/2:ℝ))).exp).neg
    exact this.congr_deriv (by push_cast; ring)
  have ht : Tendsto (fun u : ℝ => -Real.exp (-(1/2) * u^2)) atTop (𝓝 0) := by
    have : Tendsto (fun u : ℝ => Real.exp (-(1/2) * u^2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num))
    simpa using this.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).integrableOn ht]
  simp
lemma gauss_abs_mean : ∫ x, |x| ∂(gaussianReal 0 1) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| =
      (fun u : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (u * Real.exp (-(1/2) * u^2))) |x| := by
    intro x
    simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]
    ring_nf
  simp_rw [h]
  have hc := integral_comp_abs (f := fun u : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (u * Real.exp (-(1/2) * u^2)))
  rw [hc, integral_const_mul, int_Ioi_mul_exp]
  ring
lemma gauss_interval (c : ℝ) (hc : 0 ≤ c) :
    gaussianReal 0 1 {y | |y| ≤ c} ≤ ENNReal.ofReal (2 * c * (Real.sqrt (2 * Real.pi))⁻¹) := by
  have hs : {y : ℝ | |y| ≤ c} = Set.Icc (-c) c := by ext y; simp [abs_le]
  rw [gaussianReal_apply_eq_integral _ (by norm_num), hs]
  apply ENNReal.ofReal_le_ofReal
  calc ∫ x in Set.Icc (-c) c, gaussianPDFReal 0 1 x
      ≤ ∫ x in Set.Icc (-c) c, (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
          (integrableOn_const (by simp)) measurableSet_Icc fun x _ => ?_
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
        have : Real.exp (-(x - 0) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by
          have := sq_nonneg (x - 0); linarith)
        have h0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
        nlinarith
    _ = 2 * c * (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
lemma gauss_cone (r : ℝ) (hr : 0 ≤ r) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real {p : ℝ × ℝ | |p.2| ≤ r * |p.1|}
      ≤ 2 * r / Real.pi := by
  have hS : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ r * |p.1|} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hint : Integrable (fun x : ℝ => 2 * (r * |x|) * (Real.sqrt (2 * Real.pi))⁻¹)
      (gaussianReal 0 1) := by
    have : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).abs
    exact ((this.const_mul r).const_mul 2).mul_const _
  have hle : ((gaussianReal 0 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | |p.2| ≤ r * |p.1|}
      ≤ ENNReal.ofReal (∫ x, 2 * (r * |x|) * (Real.sqrt (2 * Real.pi))⁻¹ ∂(gaussianReal 0 1)) := by
    rw [Measure.prod_apply hS, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => by positivity)]
    exact lintegral_mono fun x => gauss_interval _ (by positivity)
  have hval : ∫ x, 2 * (r * |x|) * (Real.sqrt (2 * Real.pi))⁻¹ ∂(gaussianReal 0 1)
      = 2 * r / Real.pi := by
    rw [integral_mul_const, integral_const_mul, integral_const_mul, gauss_abs_mean]
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp
    rw [h2]; ring
  rw [hval] at hle
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)] at this
  exact this
lemma sign_union {t x y : ℝ} (h : Real.sign (Real.sqrt t * x + Real.sqrt (1 - t) * y) ≠ Real.sign y) :
    Real.sqrt (1 - t) * |y| ≤ Real.sqrt t * |x| := by
  by_contra hc
  push Not at hc
  have st := Real.sqrt_nonneg t
  have su := Real.sqrt_nonneg (1 - t)
  have h1 : -(Real.sqrt t * |x|) ≤ Real.sqrt t * x := by
    have := neg_abs_le x; nlinarith
  have h1' : Real.sqrt t * x ≤ Real.sqrt t * |x| := by
    have := le_abs_self x; nlinarith
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [abs_of_neg hy] at hc
    rw [Real.sign_of_neg (by nlinarith), Real.sign_of_neg hy] at h
    exact h rfl
  · subst hy; simp at hc; nlinarith [abs_nonneg x]
  · rw [abs_of_pos hy] at hc
    rw [Real.sign_of_pos (by nlinarith), Real.sign_of_pos hy] at h
    exact h rfl
lemma sign_inter {t x y : ℝ} (ht : t ≤ 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : Real.sign (Real.sqrt t * x + Real.sqrt (1 - t) * y) ≠ Real.sign y)
    (h2 : Real.sign (Real.sqrt t * (-x) + Real.sqrt (1 - t) * y) ≠ Real.sign y) : False := by
  have st := Real.sqrt_nonneg t
  have su := Real.sqrt_nonneg (1 - t)
  have key : Real.sqrt t * x = 0 ∧ Real.sqrt (1 - t) * y = 0 := by
    rcases lt_or_gt_of_ne hy with hy | hy
    · rw [Real.sign_of_neg hy] at h1 h2
      have a1 : 0 ≤ Real.sqrt t * x + Real.sqrt (1 - t) * y := by
        by_contra hc; push Not at hc; exact h1 (Real.sign_of_neg hc)
      have a2 : 0 ≤ Real.sqrt t * (-x) + Real.sqrt (1 - t) * y := by
        by_contra hc; push Not at hc; exact h2 (Real.sign_of_neg hc)
      have : Real.sqrt (1 - t) * y ≤ 0 := by nlinarith
      constructor <;> nlinarith
    · rw [Real.sign_of_pos hy] at h1 h2
      have a1 : Real.sqrt t * x + Real.sqrt (1 - t) * y ≤ 0 := by
        by_contra hc; push Not at hc; exact h1 (Real.sign_of_pos hc)
      have a2 : Real.sqrt t * (-x) + Real.sqrt (1 - t) * y ≤ 0 := by
        by_contra hc; push Not at hc; exact h2 (Real.sign_of_pos hc)
      have : 0 ≤ Real.sqrt (1 - t) * y := by nlinarith
      constructor <;> nlinarith
  have e1 : Real.sqrt t = 0 := by
    rcases mul_eq_zero.1 key.1 with h | h
    · exact h
    · exact absurd h hx
  have e2 : Real.sqrt (1 - t) = 0 := by
    rcases mul_eq_zero.1 key.2 with h | h
    · exact h
    · exact absurd h hy
  rw [Real.sqrt_eq_zero'] at e1 e2
  linarith
lemma measurableSet_disagree (t : ℝ) :
    MeasurableSet {p : ℝ × ℝ | Real.sign (Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2) ≠
      Real.sign p.2} :=
  (measurableSet_eq_fun (measurable_sign'.comp (by fun_prop))
    (measurable_sign'.comp measurable_snd)).compl
lemma null_axes : ((gaussianReal 0 1).prod (gaussianReal 0 1))
    ({p : ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ | p.2 = 0}) = 0 := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
  have e1 : {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext p; simp
  have e2 : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext p; simp
  refine measure_union_null ?_ ?_
  · rw [e1, Measure.prod_prod]; simp
  · rw [e2, Measure.prod_prod]; simp
lemma two_disagree_le (t : ℝ) (ht : t ≤ 1) :
    2 * ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {p : ℝ × ℝ | Real.sign (Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2) ≠ Real.sign p.2}
      ≤ ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | Real.sqrt (1 - t) * |p.2| ≤ Real.sqrt t * |p.1|} := by
  set ν2 := (gaussianReal 0 1).prod (gaussianReal 0 1)
  set A := {p : ℝ × ℝ | Real.sign (Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2) ≠ Real.sign p.2}
  set A' := (Prod.map (fun x : ℝ => -x) id) ⁻¹' A
  have hA : MeasurableSet A := measurableSet_disagree t
  have hA' : MeasurableSet A' := (measurable_neg.prodMap measurable_id) hA
  have hmap : ν2.map (Prod.map (fun x : ℝ => -x) id) = ν2 := by
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_id, gaussianReal_map_neg,
      Measure.map_id, neg_zero]
  have heq : ν2.real A' = ν2.real A := by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply (measurable_neg.prodMap measurable_id) hA,
      hmap]
  have hinter : ν2.real (A ∩ A') = 0 := by
    have h0 : ν2 (A ∩ A') = 0 := by
      refine measure_mono_null ?_ null_axes
      intro p hp
      simp only [Set.mem_union, Set.mem_setOf_eq]
      by_contra hc; push Not at hc
      exact sign_inter ht hc.1 hc.2 hp.1 hp.2
    simp [measureReal_def, h0]
  have hunion : A ∪ A' ⊆ {p : ℝ × ℝ | Real.sqrt (1 - t) * |p.2| ≤ Real.sqrt t * |p.1|} := by
    intro p hp
    rcases hp with hp | hp
    · exact sign_union hp
    · have := sign_union (x := -p.1) hp
      simpa [abs_neg] using this
  have hS : MeasurableSet {p : ℝ × ℝ | Real.sqrt (1 - t) * |p.2| ≤ Real.sqrt t * |p.1|} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have := measureReal_union_add_inter₀ (μ := ν2) (s := A) hA'.nullMeasurableSet
  rw [hinter, add_zero, heq] at this
  calc 2 * ν2.real A = ν2.real (A ∪ A') := by linarith
    _ ≤ _ := measureReal_mono hunion
lemma disagree_le (t : ℝ) (ht : (0 ≤ t ∧ t ≤ 1/2) ∨ t = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {p : ℝ × ℝ | Real.sign (Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2) ≠ Real.sign p.2}
      ≤ Real.sqrt t / 2 := by
  rcases ht with ⟨h0, h1⟩ | h1
  · have h2 := two_disagree_le t (by linarith)
    have hsub : {p : ℝ × ℝ | Real.sqrt (1 - t) * |p.2| ≤ Real.sqrt t * |p.1|} ⊆
        {p : ℝ × ℝ | |p.2| ≤ (Real.sqrt 2 * Real.sqrt t) * |p.1|} := by
      intro p hp
      simp only [Set.mem_setOf_eq] at hp ⊢
      have hk : 1 ≤ Real.sqrt 2 * Real.sqrt (1 - t) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.one_le_sqrt.2 (by linarith)
      have s2 := Real.sqrt_nonneg 2
      have := abs_nonneg p.2
      nlinarith
    have h3 := gauss_cone (Real.sqrt 2 * Real.sqrt t) (by positivity)
    have h4 := measureReal_mono (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) hsub
    have hs2 : Real.sqrt 2 < 3/2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpi := Real.pi_gt_three
    have st := Real.sqrt_nonneg t
    have : 2 * (Real.sqrt 2 * Real.sqrt t) / Real.pi ≤ Real.sqrt t := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · have h2 := two_disagree_le t h1.le
    have h3 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | Real.sqrt (1 - t) * |p.2| ≤ Real.sqrt t * |p.1|} ≤ 1 :=
      measureReal_le_one
    have h4 : Real.sqrt t = 1 := by rw [h1, Real.sqrt_one]
    linarith
lemma pair_law {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (i : Fin m) :
    (gaussianPair 1 cov).map (fun z : RVec m × RVec m => (z.1 i, z.2 i)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  unfold gaussianPair
  rw [show (fun z : RVec m × RVec m => (z.1 i, z.2 i)) = Prod.map (fun x => x i) (fun x => x i)
    from rfl, ← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i),
    gaussian_coord _ Matrix.PosSemidef.one, gaussian_coord _ hcov, hdiag]
  simp
lemma sign_mul_pos' {c : ℝ} (hc : 0 < c) (x : ℝ) : Real.sign (c * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc h), Real.sign_of_neg h]
  · subst h; simp
  · rw [Real.sign_of_pos (mul_pos hc h), Real.sign_of_pos h]
lemma signs_smul {m : ℕ} {c : ℝ} (hc : 0 < c) (v : RVec m) : signs (c • v) = signs v := by
  funext i; simp only [signs, Pi.smul_apply, smul_eq_mul]; exact sign_mul_pos' hc _
lemma last_step {m : ℕ} (F : RVec m → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (L : ℝ)
    (hgrad : ∀ x ∈ cube m, gradientL1 F x ≤ L)
    (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef) (hdiag : ∀ i, cov i i = 1)
    (t : ℝ) (ht : (0 ≤ t ∧ t ≤ 1/2) ∨ t = 1) :
    |(∫ z, F (signs (interpolate t z)) ∂(gaussianPair 1 cov)) -
      (∫ z, F (signs z.2) ∂(gaussianPair 1 cov))| ≤ Real.sqrt t * m * L := by
  set μ := gaussianPair 1 cov
  have hFc : Continuous F := hF.continuous
  set Adis := {p : ℝ × ℝ | Real.sign (Real.sqrt t * p.1 + Real.sqrt (1 - t) * p.2) ≠ Real.sign p.2}
  set B : Fin m → Set (RVec m × RVec m) := fun i => (fun z => (z.1 i, z.2 i)) ⁻¹' Adis
  set U := ⋃ i ∈ (Finset.univ : Finset (Fin m)), B i
  have hpm : ∀ i, Measurable (fun z : RVec m × RVec m => (z.1 i, z.2 i)) := fun i => by fun_prop
  have hBm : ∀ i, MeasurableSet (B i) := fun i => hpm i (measurableSet_disagree t)
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun i _ => hBm i
  have hL : 0 ≤ L := L_nonneg F L hgrad
  have hI1 := integrable_F_signs μ F hFc (g := fun z => interpolate t z) (interpolate_measurable t)
  have hI2 := integrable_F_signs μ F hFc (g := fun z : RVec m × RVec m => z.2) measurable_snd
  rw [← integral_sub hI1 hI2]
  have hpt : ∀ z, ‖F (signs (interpolate t z)) - F (signs z.2)‖ ≤ U.indicator (fun _ => 2 * L) z := by
    intro z
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz]
      exact F_sub_le F hF L hgrad (signs_mem_cube _) (signs_mem_cube _)
    · rw [Set.indicator_of_notMem hz]
      have heq : signs (interpolate t z) = signs z.2 := by
        funext i
        have hi : z ∉ B i := fun h => hz (Set.mem_biUnion (Finset.mem_univ i) h)
        simp only [B, Adis, Set.mem_preimage, Set.mem_setOf_eq, not_not] at hi
        simp only [signs, interpolate, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact hi
      rw [heq, sub_self, abs_zero]
  have h1 := norm_integral_le_of_norm_le ((integrable_const (μ := μ) (2 * L)).indicator hUm)
    (Filter.Eventually.of_forall hpt)
  rw [integral_indicator_const _ hUm, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have hB : ∀ i, μ.real (B i) ≤ Real.sqrt t / 2 := by
    intro i
    have : μ.real (B i) = ((gaussianReal 0 1).prod (gaussianReal 0 1)).real Adis := by
      rw [← pair_law cov hcov hdiag i, map_measureReal_apply (hpm i) (measurableSet_disagree t)]
    rw [this]; exact disagree_le t ht
  have hU : μ.real U ≤ m * (Real.sqrt t / 2) := by
    calc μ.real U ≤ ∑ i, μ.real (B i) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i : Fin m, Real.sqrt t / 2 := Finset.sum_le_sum fun i _ => hB i
      _ = m * (Real.sqrt t / 2) := by simp
  rw [smul_eq_mul]
  nlinarith
lemma map_first_snd {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) :
    ((gaussianPair 1 cov).prod (gaussian m cov)).map
      (fun p : (RVec m × RVec m) × RVec m => (p.1.1, p.2)) = gaussianPair 1 cov := by
  rw [show (fun p : (RVec m × RVec m) × RVec m => (p.1.1, p.2)) = Prod.map Prod.fst id from rfl,
    ← Measure.map_prod_map _ _ measurable_fst measurable_id]
  unfold gaussianPair
  rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id]
lemma map_triple {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef) (a b : ℝ) :
    ((gaussianPair 1 cov).prod (gaussian m cov)).map
      (fun p : (RVec m × RVec m) × RVec m => (p.1.1, a • p.1.2 + b • p.2)) =
      (gaussian m 1).prod ((gaussian m cov).map (fun x => Real.sqrt (a^2 + b^2) • x)) := by
  have h1 : (fun p : (RVec m × RVec m) × RVec m => (p.1.1, a • p.1.2 + b • p.2)) =
      (Prod.map id (fun q : RVec m × RVec m => a • q.1 + b • q.2)) ∘
        (MeasurableEquiv.prodAssoc : (RVec m × RVec m) × RVec m ≃ᵐ _) := by
    funext p; rfl
  rw [h1, ← Measure.map_map (measurable_id.prodMap (by fun_prop))
    MeasurableEquiv.prodAssoc.measurable]
  unfold gaussianPair
  rw [(measurePreserving_prodAssoc (gaussian m 1) (gaussian m cov) (gaussian m cov)).map_eq,
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, gauss_comb cov hcov]
lemma hybrid_step {m : ℕ} (hm : 0 < m) (F : RVec m → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : ConvexOn ℝ Set.univ F)
    (L K : ℝ) (hgrad : ∀ x ∈ cube m, gradientL1 F x ≤ L)
    (hhess : ∀ x ∈ cube m, hessianL1 F x ≤ K) (hL : L ≤ m)
    (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (β : ℝ) (hβ : 0 ≤ β)
    (hoff : ∀ i j, i ≠ j → |cov i j| ≤ β)
    (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) (t : ℝ) (ht : 0 < t ∧ t ≤ 1) :
    |(∫ z, F (signs (interpolate (t/2) z)) ∂(gaussianPair 1 cov)) -
      (∫ z, F (signs (interpolate t z)) ∂(gaussianPair 1 cov))| ≤ comparisonError m L K β δ := by
  have hFc : Continuous F := hF.continuous
  set μ := gaussianPair 1 cov with hμ
  set ν := gaussian m cov
  set P := μ.prod ν
  set k := Real.sqrt (1 - t) / Real.sqrt t
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  have hk : Real.sqrt t * k = Real.sqrt (1 - t) := by
    simp only [k]; field_simp
  set GA : (RVec m × RVec m) × RVec m → ℝ := fun p => F (signs (k • p.2 + interpolate (1/2) p.1))
  set GB : (RVec m × RVec m) × RVec m → ℝ := fun p => F (signs (k • p.2 + p.1.1))
  have hGA : Integrable GA P := integrable_F_signs P F hFc
    (g := fun p : (RVec m × RVec m) × RVec m => k • p.2 + interpolate (1/2) p.1)
    (by unfold interpolate; fun_prop)
  have hGB : Integrable GB P := integrable_F_signs P F hFc
    (g := fun p : (RVec m × RVec m) × RVec m => k • p.2 + p.1.1) (by fun_prop)
  have c1 : (∫ z, F (signs (interpolate t z)) ∂μ) = ∫ p, GB p ∂P := by
    have e : ∀ z : RVec m × RVec m, F (signs (interpolate t z)) = F (signs (k • z.2 + z.1)) := by
      intro z
      have : interpolate t z = Real.sqrt t • (k • z.2 + z.1) := by
        funext i
        simp only [interpolate, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (z.2 i) * hk.symm
      rw [this, signs_smul hst]
    simp_rw [e]
    have hg : Measurable (fun z : RVec m × RVec m => F (signs (k • z.2 + z.1))) :=
      hFc.measurable.comp (measurable_signs.comp (by fun_prop))
    have hm1 := map_first_snd cov
    rw [← hμ] at hm1
    rw [← hm1, integral_map (by fun_prop) hg.aestronglyMeasurable]
  have c2 : (∫ z, F (signs (interpolate (t/2) z)) ∂μ) = ∫ p, GA p ∂P := by
    set c := Real.sqrt (1 - t/2)
    have hc' : Real.sqrt ((Real.sqrt (t/2))^2 + (Real.sqrt (1 - t))^2) = c := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith [ht.2])]
      congr 1; ring
    set g2 : RVec m × RVec m → ℝ := fun q => F (signs (Real.sqrt (t/2) • q.1 + q.2))
    have hg2 : Measurable g2 := hFc.measurable.comp (measurable_signs.comp (by fun_prop))
    have hQ1 : μ.map (Prod.map id (fun x => c • x)) = (gaussian m 1).prod (ν.map (fun x => c • x)) := by
      rw [hμ]; unfold gaussianPair
      rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
    have hQ2 := map_triple cov hcov (Real.sqrt (t/2)) (Real.sqrt (1 - t))
    rw [hc'] at hQ2
    have L1 : (∫ z, F (signs (interpolate (t/2) z)) ∂μ) =
        ∫ q, g2 q ∂(μ.map (Prod.map id (fun x => c • x))) := by
      rw [integral_map (by fun_prop) hg2.aestronglyMeasurable]
      rfl
    have L2 : (∫ p, GA p ∂P) = ∫ q, g2 q ∂(P.map
        (fun p : (RVec m × RVec m) × RVec m => (p.1.1, Real.sqrt (t/2) • p.1.2 + Real.sqrt (1 - t) • p.2))) := by
      rw [integral_map (by fun_prop) hg2.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [GA, g2]
      congr 1
      have e1 : Real.sqrt (t/2) = Real.sqrt t * Real.sqrt (1/2) := by
        rw [← Real.sqrt_mul ht.1.le]; ring_nf
      have e2 : Real.sqrt (1 - 1/2 : ℝ) = Real.sqrt (1/2) := by norm_num
      have : Real.sqrt (t/2) • p.1.1 + (Real.sqrt (t/2) • p.1.2 + Real.sqrt (1 - t) • p.2) =
          Real.sqrt t • (k • p.2 + interpolate (1/2) p.1) := by
        funext i
        simp only [interpolate, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [e1, e2]
        linear_combination (p.2 i) * hk.symm
      rw [this, signs_smul hst]
    rw [L1, L2, hQ1, hQ2]
  rw [c1, c2, ← integral_sub hGA hGB, show P = μ.prod ν from rfl,
    integral_prod_symm (fun p => GA p - GB p) (hGA.sub hGB)]
  have hbound : ∀ d : RVec m, ‖∫ w, GA (w, d) - GB (w, d) ∂μ‖ ≤ comparisonError m L K β δ := by
    intro d
    have hA := integrable_F_signs μ F hFc (g := fun w : RVec m × RVec m => k • d + interpolate (1/2) w)
      (by unfold interpolate; fun_prop)
    have hB := integrable_F_signs μ F hFc (g := fun w : RVec m × RVec m => k • d + w.1) (by fun_prop)
    simp only [GA, GB]
    rw [integral_sub hA hB, Real.norm_eq_abs]
    exact theorem_6_4 hm F hF hc L K hgrad hhess hL cov hcov hdiag β hβ hoff (k • d) δ hδ
  have := norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall hbound)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact this
end BQPNotInIP.OracleSep.H64
open BQPNotInIP.OracleSep BQPNotInIP.OracleSep.H64 MeasureTheory ProbabilityTheory
theorem solution {m : ℕ} (hm : 0 < m) (F : RVec m → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : ConvexOn ℝ Set.univ F)
    (L K : ℝ) (hgrad : ∀ x ∈ cube m, gradientL1 F x ≤ L)
    (hhess : ∀ x ∈ cube m, hessianL1 F x ≤ K) (hL : L ≤ m)
    (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (β : ℝ) (hβ : 0 ≤ β)
    (hoff : ∀ i j, i ≠ j → |cov i j| ≤ β)
    (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) (T : ℕ) :
    |(∫ z, F (signs z.2) ∂(gaussianPair 1 cov)) -
      (∫ z, F (signs z.1) ∂(gaussianPair 1 cov))| ≤
      T * comparisonError m L K β δ + Real.rpow 2 (-(T:ℝ)/2) * m * L := by
  set h : ℝ → ℝ := fun t => ∫ z, F (signs (interpolate t z)) ∂(gaussianPair 1 cov) with hh
  set CE := comparisonError m L K β δ
  have h0 : (∫ z, F (signs z.2) ∂(gaussianPair 1 cov)) = h 0 := by
    simp [hh, interpolate]
  have h1 : (∫ z, F (signs z.1) ∂(gaussianPair 1 cov)) = h 1 := by
    simp [hh, interpolate]
  have hind : ∀ n : ℕ, |h ((1/2:ℝ)^n) - h 1| ≤ n * CE := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hybrid_step hm F hF hc L K hgrad hhess hL cov hcov hdiag β hβ hoff δ hδ
        ((1/2:ℝ)^n) ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      have e : (1/2:ℝ)^(n+1) = (1/2:ℝ)^n / 2 := by rw [pow_succ]; ring
      rw [e]
      have := abs_sub_le (h ((1/2:ℝ)^n / 2)) (h ((1/2:ℝ)^n)) (h 1)
      push_cast
      linarith
  have hlast0 := last_step F hF L hgrad cov hcov hdiag ((1/2:ℝ)^T) (by
    rcases Nat.eq_zero_or_pos T with hT | hT
    · right; simp [hT]
    · left; exact ⟨by positivity, by
        calc (1/2:ℝ)^T ≤ (1/2:ℝ)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hT
          _ = 1/2 := by norm_num⟩)
  have hrp : Real.rpow 2 (-(T:ℝ)/2) = Real.sqrt ((1/2:ℝ)^T) := by
    rw [show Real.rpow 2 (-(T:ℝ)/2) = (2:ℝ) ^ (-(T:ℝ)/2) from rfl]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (-(T:ℝ)/2) = -((T:ℝ) * (1/2)) by ring, Real.rpow_neg (by norm_num),
      ← Real.inv_rpow (by norm_num)]
    norm_num
  rw [h0, h1, hrp]
  have := abs_sub_le (h 0) (h ((1/2:ℝ)^T)) (h 1)
  have h2 := hind T
  rw [h0] at hlast0
  have hlast : |h ((1/2:ℝ)^T) - h 0| ≤ Real.sqrt ((1/2:ℝ)^T) * m * L := hlast0
  have t2 : |h 0 - h ((1/2:ℝ)^T)| = |h ((1/2:ℝ)^T) - h 0| := abs_sub_comm _ _
  linarith
