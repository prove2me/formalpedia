-- Prove2me | solution 1 for OnlinePerceptronIsolation.Binary.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:58:14.990975+00:00
-- url     : https://prove2.me/submissions/d667130a-0169-4a95-9769-c071d5c6d6bc

import Mathlib
import Definitions.hex_d9.hex_d0.Def_OnlinePerceptronIsolation_Binary_SignedGaussian
import Definitions.hex_75.hex_db.Def_OnlinePerceptronIsolation_Binary_Correlation
import Definitions.hex_6b.hex_67.Def_HighDimProb_Concentration_SubgaussianNorm_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter Set

namespace P5

noncomputable def stdG (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => gaussianReal 0 1

instance P5_stdG_isProb (k : ℕ) : IsProbabilityMeasure (stdG k) := by
  unfold stdG; infer_instance

def P5_col {m r : ℕ} (Y : Fin m × Fin r → ℝ) : Fin r → Fin m → ℝ := fun i j => Y (j, i)

lemma P5_col_law (m r : ℕ) :
    (ABPOnline.gaussMat m r).map P5_col = Measure.pi (fun _ : Fin r => stdG m) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin r × Fin m => gaussianReal 0 1)
    (Equiv.prodComm (Fin m) (Fin r))
  have h2 := Measure.infinitePi_map_curry (ι := Fin r) (κ := Fin m) (X := ℝ) (fun _ _ => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h2
  have hcomp : (P5_col : (Fin m × Fin r → ℝ) → _) =
      MeasurableEquiv.curry (Fin r) (Fin m) ℝ ∘
        MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm (Fin m) (Fin r)) := by
    funext Y; funext i j
    simp only [Function.comp_apply, MeasurableEquiv.coe_curry, Function.curry_apply]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (Equiv.prodComm (Fin m) (Fin r)) Y (j, i)).symm
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  unfold ABPOnline.gaussMat
  rw [h1.map_eq, h2]
  rfl

lemma P5_col_meas {m r : ℕ} : Measurable (P5_col : (Fin m × Fin r → ℝ) → _) := by
  unfold P5_col; fun_prop

lemma P5_law {m r : ℕ} (T : (Fin m → ℝ) → (Fin m → ℝ)) (hT : Measurable T) :
    (ABPOnline.gaussMat m r).map (fun Y i => T (P5_col Y i)) =
      Measure.pi (fun _ : Fin r => (stdG m).map T) := by
  rw [show (fun Y i => T (P5_col Y i)) = (fun x : Fin r → Fin m → ℝ => fun i => T (x i)) ∘ P5_col
    from rfl, ← Measure.map_map (by fun_prop) P5_col_meas, P5_col_law]
  have : IsProbabilityMeasure ((stdG m).map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  rw [Measure.pi_map_pi (fun _ => hT.aemeasurable)]

lemma P5_pdf (x : ℝ) : gaussianPDFReal 0 1 x = (√(2*π))⁻¹ * exp (-(1/2) * x^2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2; ring

lemma P5_Ioi : ∫ x in Ioi (0:ℝ), x * exp (-(1/2) * x^2) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (f := fun x : ℝ => -exp (-(1/2) * x^2)) (f' := fun x => x * exp (-(1/2) * x^2))
    (fun x _ => by
      have := ((hasDerivAt_pow 2 x).const_mul (-(1/2:ℝ))).exp.neg
      exact this.congr_deriv (by push_cast; ring))
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).integrableOn
    (by
      have : Tendsto (fun x : ℝ => -(1/2) * x^2) atTop atBot :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num)
      simpa using (tendsto_exp_atBot.comp this).neg)
  rw [h]; simp

lemma P5_absG : ∫ x, |x| ∂(gaussianReal 0 1) = √(2/π) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (fun t : ℝ => (√(2*π))⁻¹ * (t * exp (-(1/2) * t^2))) |x| := by
    funext x; simp only [smul_eq_mul, P5_pdf, sq_abs]; ring
  rw [this, integral_comp_abs (f := fun t : ℝ => (√(2*π))⁻¹ * (t * exp (-(1/2) * t^2))),
    integral_const_mul, P5_Ioi]
  rw [mul_one, show (2:ℝ) / π = 2 * 2 / (2 * π) by field_simp, sqrt_div' _ (by positivity),
    show (2:ℝ) * 2 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  field_simp

lemma P5_expG : Integrable (fun x : ℝ => exp (x^2/8)) (gaussianReal 0 1) ∧
    ∫ x, exp (x^2/8) ∂(gaussianReal 0 1) ≤ 4/3 := by
  have hfun : ∀ x : ℝ, gaussianPDFReal 0 1 x * exp (x^2/8) = (√(2*π))⁻¹ * exp (-(3/8) * x^2) := by
    intro x; rw [P5_pdf, mul_assoc, ← exp_add]; congr 2; ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    have : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • exp (x^2/8)) =
        fun x => (√(2*π))⁻¹ * exp (-(3/8) * x^2) := by
      funext x
      rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, hfun]
    rw [this]; exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, hfun]
    rw [integral_const_mul, integral_gaussian]
    rw [← sqrt_inv, ← sqrt_mul (by positivity)]
    have : (2 * π)⁻¹ * (π / (3/8)) = 4/3 := by field_simp; ring
    rw [this]
    have h1 : (1:ℝ) ≤ 4/3 := by norm_num
    calc √(4/3:ℝ) ≤ √((4/3) * (4/3)) := sqrt_le_sqrt (by norm_num)
      _ = 4/3 := sqrt_mul_self (by norm_num)



lemma P5_sqG : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

lemma P5_cov {m : ℕ} (j k : Fin m) :
    ∫ y, y j * y k ∂(stdG m) = if j = k then 1 else 0 := by
  unfold stdG
  split_ifs with h
  · subst h
    simp_rw [← sq]
    have := integral_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) (i := j)
      (f := fun x : ℝ => x ^ 2) (by fun_prop)
    exact this.trans P5_sqG
  · have hind := (iIndepFun_pi (μ := fun _ : Fin m => gaussianReal 0 1)
      (X := fun _ => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)).indepFun h
    have hind' : IndepFun (fun ω : Fin m → ℝ => ω j) (fun ω => ω k)
        (Measure.pi fun _ : Fin m => gaussianReal 0 1) := hind
    have := hind'.integral_mul_eq_mul_integral (measurable_pi_apply j).aestronglyMeasurable
      (measurable_pi_apply k).aestronglyMeasurable
    rw [show (fun y : Fin m → ℝ => y j * y k) = (fun y => y j) * (fun y => y k) from rfl, this]
    rw [integral_eval, integral_id_gaussianReal]; simp

lemma P5_absLin {m : ℕ} (c : Fin m → ℝ) :
    ∫ y, |∑ j, c j * y j| ∂(stdG m) = √(∑ j, c j ^ 2) * √(2/π) := by
  set E := EuclideanSpace ℝ (Fin m)
  let L : StrongDual ℝ E := innerSL ℝ (WithLp.toLp 2 c)
  have hfun : (fun y : Fin m → ℝ => |∑ j, c j * y j|) = (fun x : ℝ => |x|) ∘ L ∘ (WithLp.toLp 2) := by
    funext y; simp only [Function.comp_apply, L, innerSL_apply_apply]
    rw [EuclideanSpace.inner_toLp_toLp]; simp [dotProduct, mul_comm]
  have hmap : (stdG m).map (WithLp.toLp 2) = stdGaussian E := by
    unfold stdG; exact map_pi_eq_stdGaussian
  rw [hfun, show ∫ y, ((fun x : ℝ => |x|) ∘ L ∘ (WithLp.toLp 2)) y ∂(stdG m) =
      ∫ e, |L e| ∂((stdG m).map (WithLp.toLp 2)) from
      (integral_map (μ := stdG m) (φ := WithLp.toLp 2) (f := fun e : E => |L e|)
        (PiLp.continuous_toLp 2 _).measurable.aemeasurable
        (by fun_prop)).symm, hmap]
  rw [show ∫ e, |L e| ∂(stdGaussian E) = ∫ x, |x| ∂((stdGaussian E).map L) from
      (integral_map (μ := stdGaussian E) (φ := L) (f := fun x : ℝ => |x|)
        L.continuous.measurable.aemeasurable (by fun_prop)).symm]
  have hG := IsGaussian.eq_gaussianReal _ (inferInstance : IsGaussian ((stdGaussian E).map L))
  have hmean : ((stdGaussian E).map L)[id] = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simpa using integral_strongDual_stdGaussian (E := E) L
  have hvar : Var[id; (stdGaussian E).map L] = ‖WithLp.toLp 2 c‖ ^ 2 := by
    rw [variance_map (by fun_prop) (by fun_prop)]
    rw [show (id ∘ ⇑L) = ⇑L from rfl, variance_dual_stdGaussian, innerSL_apply_norm]
  have hnorm : ‖(WithLp.toLp 2 c : E)‖ = √(∑ j, c j ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [sq_abs]
  rw [hG, hmean, hvar, hnorm]
  set s := √(∑ j, c j ^ 2)
  have hs : 0 ≤ s := sqrt_nonneg _
  have hm := gaussianReal_map_const_mul (μ := 0) (v := 1) s
  have hv : gaussianReal 0 (s ^ 2).toNNReal = (gaussianReal 0 1).map (fun x => s * x) := by
    rw [hm, mul_zero]; congr 1; ext; simp [sq_nonneg]
  rw [hv, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg hs]
  rw [integral_const_mul]
  congr 1
  exact P5_absG



variable {m : ℕ}

/-- mean vector `μ = E[ϕ(Y) Y]`. -/
noncomputable def P5_mu (ϕ : (Fin m → ℝ) → ℝ) (j : Fin m) : ℝ := ∫ y, ϕ y * y j ∂(stdG m)

/-- centered summand `X = ϕ(Y) Y - μ`. -/
noncomputable def P5_T (ϕ : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) : Fin m → ℝ :=
  fun j => ϕ y * y j - P5_mu ϕ j

variable {ϕ : (Fin m → ℝ) → ℝ}

lemma P5_sq_one (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (y : Fin m → ℝ) : ϕ y * ϕ y = 1 := by
  rcases hs y with h | h <;> rw [h] <;> norm_num

lemma P5_abs_one (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (y : Fin m → ℝ) : |ϕ y| = 1 := by
  rcases hs y with h | h <;> rw [h] <;> norm_num

lemma P5_int_coord (j : Fin m) : Integrable (fun y : Fin m → ℝ => y j) (stdG m) := by
  unfold stdG; exact integrable_eval IsGaussian.integrable_id

lemma P5_memLp2 (j : Fin m) : MemLp (fun y : Fin m → ℝ => y j) 2 (stdG m) := by
  unfold stdG
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval _ j)

lemma P5_int_prod (j k : Fin m) : Integrable (fun y : Fin m → ℝ => y j * y k) (stdG m) :=
  (P5_memLp2 j).integrable_mul (P5_memLp2 k)

lemma P5_int_phi (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j : Fin m) :
    Integrable (fun y => ϕ y * y j) (stdG m) :=
  Integrable.mono' (P5_int_coord j).norm (hϕ.mul (measurable_pi_apply j)).aestronglyMeasurable
    (ae_of_all _ fun y => by simp [abs_mul, P5_abs_one hs])

lemma P5_musq (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) :
    ∑ j, P5_mu ϕ j ^ 2 ≤ 2 / π := by
  set S := ∑ j, P5_mu ϕ j ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun y => P5_mu ϕ j * (ϕ y * y j)) (stdG m) :=
    fun j _ => (P5_int_phi hϕ hs j).const_mul _
  have h1 : S = ∫ y, ϕ y * ∑ j, P5_mu ϕ j * y j ∂(stdG m) := by
    have : (fun y => ϕ y * ∑ j, P5_mu ϕ j * y j) = fun y => ∑ j, P5_mu ϕ j * (ϕ y * y j) := by
      funext y; rw [Finset.mul_sum]; congr 1; funext j; ring
    rw [this, integral_finsetSum _ hint]
    simp_rw [integral_const_mul]
    simp [hSdef, P5_mu, sq]
  have h2 : S ≤ √S * √(2/π) := by
    have hfun : (fun y => ϕ y * ∑ j, P5_mu ϕ j * y j) = fun y => ∑ j, P5_mu ϕ j * (ϕ y * y j) := by
      funext y; rw [Finset.mul_sum]; congr 1; funext j; ring
    calc S = ∫ y, ϕ y * ∑ j, P5_mu ϕ j * y j ∂(stdG m) := h1
      _ ≤ ∫ y, |∑ j, P5_mu ϕ j * y j| ∂(stdG m) := by
        refine integral_mono ?_ ?_ ?_
        · rw [hfun]; exact integrable_finset_sum _ hint
        · exact (integrable_finset_sum _ fun j _ => (P5_int_coord j).const_mul (P5_mu ϕ j)).abs
        · intro y
          calc ϕ y * ∑ j, P5_mu ϕ j * y j ≤ |ϕ y * ∑ j, P5_mu ϕ j * y j| := le_abs_self _
            _ = |∑ j, P5_mu ϕ j * y j| := by rw [abs_mul, P5_abs_one hs, one_mul]
      _ = √S * √(2/π) := P5_absLin _
  have h3 : √S ≤ √(2/π) := by
    rcases eq_or_lt_of_le (sqrt_nonneg S) with h | h
    · rw [← h]; positivity
    · have := mul_self_sqrt hS0
      nlinarith
  calc S = √S ^ 2 := (sq_sqrt hS0).symm
    _ ≤ √(2/π) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h3 2
    _ = 2/π := sq_sqrt (by positivity)

lemma P5_mu_sq_le_one (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j : Fin m) :
    P5_mu ϕ j ^ 2 ≤ 1 := by
  have h1 : P5_mu ϕ j ^ 2 ≤ ∑ k, P5_mu ϕ k ^ 2 :=
    Finset.single_le_sum (f := fun k => P5_mu ϕ k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
  linarith [P5_musq hϕ hs]

lemma P5_T_meas (hϕ : Measurable ϕ) : Measurable (P5_T ϕ) :=
  measurable_pi_lambda _ (fun j => (hϕ.mul (measurable_pi_apply j)).sub measurable_const)

lemma P5_mean (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j : Fin m) :
    ∫ y, P5_T ϕ y j ∂(stdG m) = 0 := by
  simp only [P5_T]
  rw [integral_sub (P5_int_phi hϕ hs j) (integrable_const _), integral_const]
  simp [P5_mu]

lemma P5_covT (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j k : Fin m) :
    ∫ y, P5_T ϕ y j * P5_T ϕ y k ∂(stdG m) =
      (if j = k then 1 else 0) - P5_mu ϕ j * P5_mu ϕ k := by
  have hpt : (fun y => P5_T ϕ y j * P5_T ϕ y k) = fun y =>
      ((P5_mu ϕ j * P5_mu ϕ k - P5_mu ϕ j * (ϕ y * y k)) - P5_mu ϕ k * (ϕ y * y j))
        + y j * y k := by
    funext y; simp only [P5_T]
    linear_combination (y j * y k) * P5_sq_one hs y
  rw [hpt, integral_add, integral_sub, integral_sub, integral_const, integral_const_mul,
    integral_const_mul, P5_cov]
  · simp [P5_mu]; ring
  · exact integrable_const _
  · exact (P5_int_phi hϕ hs k).const_mul _
  · exact (integrable_const _).sub ((P5_int_phi hϕ hs k).const_mul _)
  · exact (P5_int_phi hϕ hs j).const_mul _
  · exact ((integrable_const _).sub ((P5_int_phi hϕ hs k).const_mul _)).sub
      ((P5_int_phi hϕ hs j).const_mul _)
  · exact P5_int_prod j k

lemma P5_exp18 : exp (1/8 : ℝ) ≤ 3/2 := by
  have := Real.exp_bound' (x := 1/8) (by norm_num) (by norm_num) (n := 1) (by norm_num)
  norm_num at this; linarith

lemma P5_subg (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j : Fin m) :
    Integrable (fun y => exp ((P5_T ϕ y j) ^ 2 / 4 ^ 2)) (stdG m) ∧
      ∫ y, exp ((P5_T ϕ y j) ^ 2 / 4 ^ 2) ∂(stdG m) ≤ 2 := by
  have hμ1 := P5_mu_sq_le_one hϕ hs j
  have hpt : ∀ y : Fin m → ℝ, exp ((P5_T ϕ y j) ^ 2 / 4 ^ 2) ≤ exp (1/8) * exp ((y j) ^ 2 / 8) := by
    intro y
    rw [← exp_add]; apply exp_le_exp.mpr
    simp only [P5_T]
    have h1 := P5_sq_one hs y
    nlinarith [sq_nonneg (P5_mu ϕ j + ϕ y * y j)]
  have hgi : Integrable (fun x : ℝ => exp (x ^ 2 / 8)) (gaussianReal 0 1) := P5_expG.1
  have hint : Integrable (fun y : Fin m → ℝ => exp (1/8) * exp ((y j) ^ 2 / 8)) (stdG m) := by
    unfold stdG
    exact (integrable_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) (i := j)
      (f := fun x : ℝ => exp (x ^ 2 / 8)) hgi).const_mul _
  have hmeas : Measurable (fun y => exp ((P5_T ϕ y j) ^ 2 / 4 ^ 2)) :=
    measurable_exp.comp ((((measurable_pi_apply j).comp (P5_T_meas hϕ)).pow_const 2).div_const _)
  have hI : Integrable (fun y => exp ((P5_T ϕ y j) ^ 2 / 4 ^ 2)) (stdG m) :=
    Integrable.mono' hint hmeas.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hpt y)
  refine ⟨hI, ?_⟩
  calc ∫ y, exp ((P5_T ϕ y j) ^ 2 / 4 ^ 2) ∂(stdG m)
      ≤ ∫ y, exp (1/8) * exp ((y j) ^ 2 / 8) ∂(stdG m) := integral_mono hI hint hpt
    _ = exp (1/8) * ∫ x, exp (x ^ 2 / 8) ∂(gaussianReal 0 1) := by
        rw [integral_const_mul]; congr 1; unfold stdG
        exact integral_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) (i := j)
          (f := fun x : ℝ => exp (x ^ 2 / 8)) (by fun_prop)
    _ ≤ 3/2 * (4/3) := by
        apply mul_le_mul P5_exp18 P5_expG.2 (integral_nonneg fun _ => (exp_pos _).le) (by norm_num)
    _ = 2 := by norm_num



lemma P5_memLpT (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j : Fin m) :
    MemLp (fun y => P5_T ϕ y j) 2 (stdG m) := by
  have h1 : MemLp (fun y : Fin m → ℝ => ϕ y * y j) 2 (stdG m) :=
    (P5_memLp2 j).mono (hϕ.mul (measurable_pi_apply j)).aestronglyMeasurable
      (ae_of_all _ fun y => by simp [abs_mul, P5_abs_one hs])
  exact h1.sub (memLp_const _)

lemma P5_integral_signed (hϕ : Measurable ϕ) {r : ℕ} (i : Fin r) (j : Fin m) :
    ∫ Y, OnlinePerceptronIsolation.Binary.signedColumn ϕ i Y j ∂(ABPOnline.gaussMat m r) =
      P5_mu ϕ j := by
  have hf : Measurable (fun x : Fin r → Fin m → ℝ => ϕ (x i) * x i j) :=
    (hϕ.comp (measurable_pi_apply i)).mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have : (fun Y => OnlinePerceptronIsolation.Binary.signedColumn ϕ i Y j) =
      fun Y => (fun x : Fin r → Fin m → ℝ => ϕ (x i) * x i j) (P5_col Y) := rfl
  rw [this, ← integral_map P5_col_meas.aemeasurable hf.aestronglyMeasurable, P5_col_law]
  exact integral_comp_eval (μ := fun _ : Fin r => stdG m) (i := i) (f := fun y => ϕ y * y j)
    (hϕ.mul (measurable_pi_apply j)).aestronglyMeasurable

lemma P5_centered_eq (hϕ : Measurable ϕ) {r : ℕ} :
    (fun i => OnlinePerceptronIsolation.Binary.centeredColumn (r := r) ϕ i) =
      fun i Y => P5_T ϕ (P5_col Y i) := by
  funext i Y j
  unfold OnlinePerceptronIsolation.Binary.centeredColumn
  rw [P5_integral_signed hϕ i j]
  rfl

lemma P5_Xmeas (hϕ : Measurable ϕ) {r : ℕ} (i : Fin r) :
    Measurable (fun Y : Fin m × Fin r → ℝ => P5_T ϕ (P5_col Y i)) :=
  (P5_T_meas hϕ).comp ((measurable_pi_apply i).comp P5_col_meas)

lemma P5_law_i (hϕ : Measurable ϕ) {r : ℕ} (i : Fin r) :
    (ABPOnline.gaussMat m r).map (fun Y => P5_T ϕ (P5_col Y i)) = (stdG m).map (P5_T ϕ) := by
  have hm : Measurable (fun Y : Fin m × Fin r → ℝ => fun i => P5_T ϕ (P5_col Y i)) :=
    measurable_pi_lambda _ (fun i => P5_Xmeas hϕ i)
  have : (fun Y => P5_T ϕ (P5_col Y i)) =
      Function.eval i ∘ (fun Y : Fin m × Fin r → ℝ => fun i => P5_T ϕ (P5_col Y i)) := rfl
  rw [this, ← Measure.map_map (measurable_pi_apply i) hm, P5_law _ (P5_T_meas hϕ)]
  haveI : IsProbabilityMeasure ((stdG m).map (P5_T ϕ)) :=
    Measure.isProbabilityMeasure_map (P5_T_meas hϕ).aemeasurable
  exact (measurePreserving_eval (fun _ : Fin r => (stdG m).map (P5_T ϕ)) i).map_eq

lemma P5_covT' (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) (j k : Fin m) :
    cov[fun y => P5_T ϕ y j, fun y => P5_T ϕ y k; stdG m] =
      (if j = k then 1 else 0) - P5_mu ϕ j * P5_mu ϕ k := by
  rw [covariance_eq_sub (P5_memLpT hϕ hs j) (P5_memLpT hϕ hs k)]
  rw [show ((fun y => P5_T ϕ y j) * fun y => P5_T ϕ y k) = fun y => P5_T ϕ y j * P5_T ϕ y k
    from rfl, P5_covT hϕ hs, P5_mean hϕ hs j, P5_mean hϕ hs k]
  ring

lemma P5_spec (μ : Fin m → ℝ) (hμ : ∑ i, μ i ^ 2 ≤ 2 / π) (x : Fin m → ℝ) :
    (1 - 2 / π) * (∑ i, x i ^ 2) ≤
      ∑ a, ∑ b, x a * CODATA.corr (fun j k => (if j = k then (1:ℝ) else 0) - μ j * μ k) a b * x b := by
  have hπ : 2 / π < 1 := by rw [div_lt_one pi_pos]; linarith [pi_gt_three]
  have hμ1 : ∀ a, μ a ^ 2 < 1 := fun a =>
    lt_of_le_of_lt ((Finset.single_le_sum (f := fun k => μ k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)).trans hμ) hπ
  set D : Fin m → ℝ := fun a => √(1 - μ a ^ 2) with hD
  have hDpos : ∀ a, 0 < D a := fun a => sqrt_pos.mpr (by linarith [hμ1 a])
  have hD2 : ∀ a, D a ^ 2 = 1 - μ a ^ 2 := fun a => sq_sqrt (by linarith [hμ1 a])
  set y : Fin m → ℝ := fun a => x a / D a with hy
  have he : ∀ a b, x a * CODATA.corr (fun j k => (if j = k then (1:ℝ) else 0) - μ j * μ k) a b * x b
      = (if a = b then y a * y b else 0) - (μ a * y a) * (μ b * y b) := by
    intro a b
    unfold CODATA.corr
    beta_reduce
    have haa : (if a = a then (1:ℝ) else 0) - μ a * μ a = D a ^ 2 := by rw [hD2]; simp; ring
    have hbb : (if b = b then (1:ℝ) else 0) - μ b * μ b = D b ^ 2 := by rw [hD2]; simp; ring
    rw [haa, hbb, sqrt_mul (sq_nonneg _), sqrt_sq (hDpos a).le, sqrt_sq (hDpos b).le]
    have ha := (hDpos a).ne'; have hb := (hDpos b).ne'
    simp only [hy]
    split_ifs with h
    · subst h; field_simp
    · field_simp; ring
  simp_rw [he, Finset.sum_sub_distrib]
  have e1 : ∑ a, ∑ b, (if a = b then y a * y b else 0) = ∑ a, y a ^ 2 := by
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_ite_eq]; simp [sq]
  have e2 : ∑ a, ∑ b, (μ a * y a) * (μ b * y b) = (∑ a, μ a * y a) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [e1, e2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ μ y
  have hyx : ∑ i, x i ^ 2 ≤ ∑ a, y a ^ 2 := by
    apply Finset.sum_le_sum; intro a _
    simp only [hy, div_pow, hD2]
    rw [le_div_iff₀ (by linarith [hμ1 a])]
    nlinarith [sq_nonneg (x a), sq_nonneg (μ a), sq_nonneg (x a * μ a)]
  have hY0 : 0 ≤ ∑ a, y a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0 ≤ 1 - 2 / π := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hμ hY0, mul_le_mul_of_nonneg_left hyx h1]

theorem P5_core (hϕ : Measurable ϕ) (hs : ∀ y, ϕ y = 1 ∨ ϕ y = -1) {r : ℕ} (hr : 0 < r)
    (X : Fin r → (Fin m × Fin r → ℝ) → Fin m → ℝ) (hX : X = fun i Y => P5_T ϕ (P5_col Y i)) :
    let P := ABPOnline.gaussMat m r
    let S := OnlinePerceptronIsolation.Binary.covMatrix P
      (OnlinePerceptronIsolation.Binary.normalizedSum X)
    iIndepFun X P ∧
    (∀ i k : Fin r, IdentDistrib (X i) (X k) P P) ∧
    (∀ j : Fin m, 0 < S j j) ∧
    (∀ (i : Fin r) (j : Fin m),
      HighDimProb.Concentration.subgaussianNorm P
        (fun Y => X i Y j / OnlinePerceptronIsolation.Binary.marginalSD S j) ≤ ENNReal.ofReal 7) ∧
    0 < (1 - 2 / Real.pi : ℝ) ∧
    OnlinePerceptronIsolation.Binary.HasSpectralLowerBound (CODATA.corr S) (1 - 2 / Real.pi) := by
  intro P S
  subst hX
  have hPprob : IsProbabilityMeasure P := by
    show IsProbabilityMeasure (ABPOnline.gaussMat m r)
    unfold ABPOnline.gaussMat; infer_instance
  have hπ : 2 / π < 1 := by rw [div_lt_one pi_pos]; linarith [pi_gt_three]
  have hμ := P5_musq hϕ hs
  have hmu1 : ∀ j, P5_mu ϕ j ^ 2 ≤ 2 / π := fun j =>
    (Finset.single_le_sum (f := fun k => P5_mu ϕ k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans hμ
  have hXm := fun i : Fin r => P5_Xmeas (m := m) hϕ i
  -- independence
  have hind : iIndepFun (fun i Y => P5_T ϕ (P5_col Y i)) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hXm i).aemeasurable)).2 ?_
    beta_reduce
    rw [P5_law _ (P5_T_meas hϕ)]
    congr 1; funext i; rw [P5_law_i hϕ i]
  -- memLp
  have hmemX : ∀ (i : Fin r) (j : Fin m), MemLp (fun Y => P5_T ϕ (P5_col Y i) j) 2 P := by
    intro i j
    have hmp : MeasurePreserving (fun Y => P5_T ϕ (P5_col Y i)) P ((stdG m).map (P5_T ϕ)) :=
      ⟨hXm i, P5_law_i hϕ i⟩
    have : MemLp (fun z : Fin m → ℝ => z j) 2 ((stdG m).map (P5_T ϕ)) :=
      (memLp_map_measure_iff (measurable_pi_apply j).aestronglyMeasurable
        (P5_T_meas hϕ).aemeasurable).2 (P5_memLpT hϕ hs j)
    exact this.comp_measurePreserving hmp
  -- diagonal covariance
  have hcovI : ∀ (i : Fin r) (j k : Fin m),
      cov[fun Y => P5_T ϕ (P5_col Y i) j, fun Y => P5_T ϕ (P5_col Y i) k; P] =
        (if j = k then 1 else 0) - P5_mu ϕ j * P5_mu ϕ k := by
    intro i j k
    have h1 := covariance_map (μ := P) (X := fun z : Fin m → ℝ => z j) (Y := fun z => z k)
      (Z := fun Y => P5_T ϕ (P5_col Y i)) (measurable_pi_apply j).aestronglyMeasurable
      (measurable_pi_apply k).aestronglyMeasurable (hXm i).aemeasurable
    rw [P5_law_i hϕ i] at h1
    have h2 := covariance_map (μ := stdG m) (X := fun z : Fin m → ℝ => z j) (Y := fun z => z k)
      (Z := P5_T ϕ) (measurable_pi_apply j).aestronglyMeasurable
      (measurable_pi_apply k).aestronglyMeasurable (P5_T_meas hϕ).aemeasurable
    exact (h1.symm.trans h2).trans (P5_covT' hϕ hs j k)
  -- covariance matrix
  have hS : ∀ j k, S j k = (if j = k then 1 else 0) - P5_mu ϕ j * P5_mu ϕ k := by
    intro j k
    show cov[fun Y => (∑ i, P5_T ϕ (P5_col Y i) j) / √r,
      fun Y => (∑ i, P5_T ϕ (P5_col Y i) k) / √r; P] = _
    rw [covariance_fun_div_left, covariance_fun_div_right,
      covariance_fun_sum_fun_sum (fun i => hmemX i j) (fun i => hmemX i k)]
    have hoff : ∀ i i' : Fin r,
        cov[fun Y => P5_T ϕ (P5_col Y i) j, fun Y => P5_T ϕ (P5_col Y i') k; P] =
          if i = i' then (if j = k then 1 else 0) - P5_mu ϕ j * P5_mu ϕ k else 0 := by
      intro i i'
      by_cases h : i = i'
      · rw [if_pos h]; subst h; exact hcovI i j k
      · rw [if_neg h]
        have hij := hind.indepFun h
        have := hij.comp (measurable_pi_apply j) (measurable_pi_apply k)
        exact this.covariance_eq_zero (hmemX i j) (hmemX i' k)
    simp_rw [hoff, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    rw [div_div, ← sqrt_mul hr'.le, sqrt_mul_self hr'.le]
    field_simp
  have hSjj : ∀ j, S j j = 1 - P5_mu ϕ j ^ 2 := fun j => by rw [hS]; simp; ring
  refine ⟨hind, ?_, ?_, ?_, by linarith, ?_⟩
  · intro i k
    exact ⟨(hXm i).aemeasurable, (hXm k).aemeasurable, by rw [P5_law_i hϕ i, P5_law_i hϕ k]⟩
  · intro j; rw [hSjj]; linarith [hmu1 j]
  · intro i j
    set σ := OnlinePerceptronIsolation.Binary.marginalSD S j with hσ
    have hσ2 : σ ^ 2 = 1 - P5_mu ϕ j ^ 2 := by
      rw [hσ, OnlinePerceptronIsolation.Binary.marginalSD, hSjj, sq_sqrt (by linarith [hmu1 j])]
    have hσb : 16 ≤ 49 * σ ^ 2 := by
      rw [hσ2]
      have : 2 / π < 2 / 3 := by
        rw [div_lt_div_iff₀ pi_pos (by norm_num)]; linarith [pi_gt_three]
      linarith [hmu1 j]
    set g : (Fin m → ℝ) → ℝ := fun z => Real.exp ((z j / σ) ^ 2 / 7 ^ 2) with hg
    have hgm : Measurable g := by
      rw [hg]; fun_prop
    have hpt : ∀ y, g (P5_T ϕ y) ≤ Real.exp ((P5_T ϕ y j) ^ 2 / 4 ^ 2) := by
      intro y; rw [hg]; apply exp_le_exp.mpr
      rw [div_pow, div_div]
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
      nlinarith
    obtain ⟨hI1, hI2⟩ := P5_subg hϕ hs j
    have hIs : Integrable (fun y => g (P5_T ϕ y)) (stdG m) :=
      Integrable.mono' hI1 (hgm.comp (P5_T_meas hϕ)).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hpt y)
    have hle : ∫ y, g (P5_T ϕ y) ∂(stdG m) ≤ 2 :=
      (integral_mono hIs hI1 hpt).trans hI2
    have hInt : Integrable (fun Y => g (P5_T ϕ (P5_col Y i))) P := by
      have := (integrable_map_measure hgm.aestronglyMeasurable (P5_T_meas hϕ).aemeasurable).2 hIs
      rw [← P5_law_i hϕ i] at this
      exact (integrable_map_measure hgm.aestronglyMeasurable (hXm i).aemeasurable).1 this
    have hval : ∫ Y, g (P5_T ϕ (P5_col Y i)) ∂P = ∫ y, g (P5_T ϕ y) ∂(stdG m) := by
      rw [← integral_map (hXm i).aemeasurable hgm.aestronglyMeasurable, P5_law_i hϕ i,
        integral_map (P5_T_meas hϕ).aemeasurable hgm.aestronglyMeasurable]
    unfold HighDimProb.Concentration.subgaussianNorm
    exact iInf_le_of_le 7 (iInf_le_of_le (by norm_num) (iInf_le_of_le hInt
      (iInf_le_of_le (hval ▸ hle) le_rfl)))
  · intro x
    have hSf : S = fun j k => (if j = k then (1:ℝ) else 0) - P5_mu ϕ j * P5_mu ϕ k := by
      funext j k; exact hS j k
    rw [hSf]
    exact P5_spec _ hμ x

end P5

open OnlinePerceptronIsolation.Binary in
theorem solution : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (m r : ℕ), 3 ≤ m → 3 ≤ r →
      ∀ (ϕ : (Fin m → ℝ) → ℝ), Measurable ϕ →
        (∀ y, ϕ y = 1 ∨ ϕ y = -1) →
        let P := ABPOnline.gaussMat m r
        let X := centeredColumn (r := r) ϕ
        let S := covMatrix P (normalizedSum X)
        iIndepFun X P ∧
        (∀ i k : Fin r, IdentDistrib (X i) (X k) P P) ∧
        (∀ j : Fin m, 0 < S j j) ∧
        (∀ (i : Fin r) (j : Fin m),
          HighDimProb.Concentration.subgaussianNorm P
            (fun Y => X i Y j / marginalSD S j) ≤ ENNReal.ofReal K) ∧
        0 < (1 - 2 / Real.pi : ℝ) ∧
        HasSpectralLowerBound (CODATA.corr S) (1 - 2 / Real.pi) := by
  refine ⟨7, by norm_num, ?_⟩
  intro m r _ hr ϕ hϕ hs
  exact P5.P5_core hϕ hs (by omega) _ (P5.P5_centered_eq hϕ)
