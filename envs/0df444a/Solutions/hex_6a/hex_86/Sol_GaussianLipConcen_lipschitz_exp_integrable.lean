-- Prove2me | solution 1 for GaussianLipConcen.lipschitz_exp_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:25:48.983731+00:00
-- url     : https://prove2.me/submissions/68aa9f29-70cc-4b15-a382-4d7364bdf673

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_e1.hex_2f.Thm_LipschitzConcentration_lipschitz_linear_growth


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
namespace GaussianLipConcen
theorem _root_.solution {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f)
    (t : ℝ) :
    Integrable (fun x => exp (t * (f x - ∫ y, f y ∂(stdGaussianPi n))))
        (stdGaussianPi n) := by
  -- Key constant: C = |f(0)| + |E[f]|
  let Ef := ∫ y, f y ∂(stdGaussianPi n)
  let C := |f 0| + |Ef|
  -- Lipschitz linear growth: |f(x)| ≤ |f(0)| + L * ‖x‖
  have h_growth : ∀ x, |f x| ≤ |f 0| + L * ‖x‖ :=
    fun x => LipschitzConcentration.lipschitz_linear_growth f L hL hf_lip x
  -- Pi-norm bound: ‖x‖ ≤ ∑ᵢ |xᵢ|
  have h_norm_sum : ∀ x : Fin n → ℝ, ‖x‖ ≤ ∑ i, |x i| := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (x i))]
    intro i
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  -- Bound on centered function: |f(x) - E[f]| ≤ C + L * ∑ᵢ |xᵢ|
  have h_centered_bound : ∀ x, |f x - Ef| ≤ C + L * ∑ i, |x i| := by
    intro x
    calc |f x - Ef| ≤ |f x| + |Ef| := abs_sub (f x) Ef
      _ ≤ (|f 0| + L * ‖x‖) + |Ef| := by linarith [h_growth x]
      _ = C + L * ‖x‖ := by ring
      _ ≤ C + L * ∑ i, |x i| := by
        have := h_norm_sum x
        nlinarith
  -- The dominating function: exp(|t| * (C + L * ∑ᵢ |xᵢ|))
  -- = exp(|t| * C) * ∏ᵢ exp(|t| * L * |xᵢ|)
  -- To show integrability of ∏ᵢ exp(c * |xᵢ|), use Integrable.fintype_prod
  -- Each factor exp(c * |y|) is integrable under gaussianReal 0 1
  have h_factor_int : ∀ c : ℝ, Integrable (fun y : ℝ => exp (c * |y|)) (gaussianReal 0 1) := by
    intro c
    apply integrable_exp_mul_abs
    · exact integrable_exp_mul_gaussianReal c
    · have : (fun y => exp (-c * y)) = (fun y => exp ((-c) * y)) := by ext; ring_nf
      rw [this]
      exact integrable_exp_mul_gaussianReal (-c)
  -- Product integrability: ∏ᵢ exp(c * |xᵢ|) is integrable under stdGaussianPi
  have h_prod_int : ∀ c : ℝ, Integrable (fun x : Fin n → ℝ => ∏ i, exp (c * |x i|))
      (stdGaussianPi n) := by
    intro c
    unfold stdGaussianPi
    exact Integrable.fintype_prod (fun _ => h_factor_int c)
  -- Convert product to sum in exponent
  have h_exp_sum_eq : ∀ c (y : Fin n → ℝ), exp (c * ∑ i, |y i|) = ∏ i : Fin n, exp (c * |y i|) := by
    intro c y
    rw [mul_sum, exp_sum]
  -- Integrability of exp(c * ∑ᵢ |xᵢ|)
  have h_sum_int : ∀ c : ℝ, Integrable (fun x : Fin n → ℝ => exp (c * ∑ i, |x i|))
      (stdGaussianPi n) := by
    intro c
    simp_rw [h_exp_sum_eq]
    exact h_prod_int c
  -- The full dominating function exp(|t| * C) * exp(|t| * L * ∑ᵢ |xᵢ|)
  let g : (Fin n → ℝ) → ℝ := fun x => exp (|t| * C) * exp (|t| * L * ∑ i, |x i|)
  have hg_int : Integrable g (stdGaussianPi n) :=
    (h_sum_int (|t| * L)).const_mul (exp (|t| * C))
  -- The original function is bounded by g
  have h_bound : ∀ x, |exp (t * (f x - Ef))| ≤ g x := by
    intro x
    rw [abs_exp]
    have h1 : t * (f x - Ef) ≤ |t| * |f x - Ef| := by
      calc t * (f x - Ef) ≤ |t * (f x - Ef)| := le_abs_self _
        _ = |t| * |f x - Ef| := abs_mul _ _
    have h2 : |t| * |f x - Ef| ≤ |t| * (C + L * ∑ i, |x i|) := by
      apply mul_le_mul_of_nonneg_left (h_centered_bound x) (abs_nonneg _)
    calc exp (t * (f x - Ef)) ≤ exp (|t| * |f x - Ef|) := exp_le_exp.mpr h1
      _ ≤ exp (|t| * (C + L * ∑ i, |x i|)) := exp_le_exp.mpr h2
      _ = exp (|t| * C + |t| * L * ∑ i, |x i|) := by ring_nf
      _ = exp (|t| * C) * exp (|t| * L * ∑ i, |x i|) := exp_add _ _
      _ = g x := rfl
  -- Apply Integrable.mono'
  apply Integrable.mono' hg_int
  · -- exp(t * (f x - Ef)) is continuous, hence measurable
    have h_cont : Continuous (fun x => exp (t * (f x - Ef))) :=
      continuous_exp.comp ((continuous_const.mul (hf_lip.continuous.sub continuous_const)))
    exact h_cont.aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    exact h_bound x
end GaussianLipConcen
