-- Prove2me | solution 1 for SYK.GaussianConcentration.gaussian_cov_bound_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:31.770143+00:00
-- url     : https://prove2.me/submissions/d1c73a61-7734-4a0d-824b-4528f4ff921a

module
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Probability.Distributions.Fernique
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
public import Theorems.hex_d1.hex_75.Thm_SYK_GaussianConcentration_gaussian_cov_repr
public import Theorems.hex_a7.hex_d5.Thm_SYK_GaussianConcentration_integrable_exp_mul_norm

section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open intervalIntegral
namespace SYK.GaussianConcentration
variable {ι : Type*} [Fintype ι]
private lemma contDiff_abs_le_of_gradient_le {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hF : ContDiff ℝ 1 F) (hgrad : ∀ x, ‖gradient F x‖ ≤ L) (x : EuclideanSpace ℝ ι) :
    |F x| ≤ |F 0| + L * ‖x‖ := by
  have hfd : ∀ y, ‖fderiv ℝ F y‖ ≤ L := by
    intro y
    have hh : ‖gradient F y‖ = ‖fderiv ℝ F y‖ := by
      rw [gradient]
      exact LinearIsometryEquiv.norm_map _ _
    rw [← hh]
    exact hgrad y
  have hlip : LipschitzWith L.toNNReal F := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (by norm_num))
    intro y
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal L hL]
    exact hfd y
  have hb := hlip.dist_le_mul x 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero, Real.coe_toNNReal L hL, Real.norm_eq_abs] at hb
  calc
    |F x| = |F x - F 0 + F 0| := congrArg abs (sub_add_cancel (F x) (F 0)).symm
    _ ≤ |F x - F 0| + |F 0| := abs_add_le _ _
    _ ≤ |F 0| + L * ‖x‖ := by
      simpa only [add_comm] using add_le_add_right hb |F 0|
private lemma gradient_exp_smul {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (hF : ContDiff ℝ 1 F) (s : ℝ) (x : EuclideanSpace ℝ ι) :
    gradient (fun y => Real.exp (s * F y)) x = (s * Real.exp (s * F x)) • gradient F x := by
  have hd : HasFDerivAt F (fderiv ℝ F x) x :=
    (hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hexp : HasFDerivAt (fun y => Real.exp (s * F y))
      ((s * Real.exp (s * F x)) • fderiv ℝ F x) x := by
    have h1 : HasFDerivAt (fun y => s * F y) (s • fderiv ℝ F x) x := hd.const_mul s
    simpa only [smul_smul, mul_comm] using h1.exp
  rw [gradient, gradient, hexp.fderiv, map_smul]
private lemma gaussian_cov_H_bound (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hF : ContDiff ℝ 1 F) (hgrad : ∀ x, ‖gradient F x‖ ≤ L) (s θ : ℝ) :
    |∫ x, ∫ y, inner ℝ (gradient (fun z => Real.exp (s * F z)) x)
          (gradient F (Real.cos θ • x - Real.sin θ • y))
          ∂(standardGaussianMeasureOnEuclidean ι) ∂(standardGaussianMeasureOnEuclidean ι)|
      ≤ |s| * L ^ 2 * ∫ x, Real.exp (s * F x) ∂(standardGaussianMeasureOnEuclidean ι) := by
  refine le_trans (MeasureTheory.norm_integral_le_integral_norm (_ : EuclideanSpace ℝ ι → ℝ))
    (le_trans (MeasureTheory.integral_mono_of_nonneg
      (g := fun x => |s| * L ^ 2 * Real.exp (s * F x)) ?_ ?_ ?_) ?_)
  · exact Filter.Eventually.of_forall fun x => norm_nonneg _
  · refine MeasureTheory.Integrable.const_mul ?_ _
    have h_integrable : ∀ x, |F x| ≤ |F 0| + L * ‖x‖ :=
      contDiff_abs_le_of_gradient_le F L hL hF hgrad
    refine MeasureTheory.Integrable.mono' (g := fun x => Real.exp (|s| * (|F 0| + L * ‖x‖))) ?_
      ?_ ?_
    · convert integrable_exp_mul_norm (|s| * L) |> fun h => h.const_mul (Real.exp (|s| * |F
        0|)) using 2
      rw [← Real.exp_add]
      congr 1
      ring
    · exact Continuous.aestronglyMeasurable (by exact Real.continuous_exp.comp
                                                  (continuous_const.mul hF.continuous))
    · filter_upwards [] with x using
        by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          apply Real.exp_le_exp.mpr
          calc
            s * F x ≤ |s * F x| := le_abs_self _
            _ = |s| * |F x| := abs_mul _ _
            _ ≤ |s| * (|F 0| + L * ‖x‖) :=
              mul_le_mul_of_nonneg_left (h_integrable x) (abs_nonneg s)
  · refine Filter.Eventually.of_forall fun x => ?_
    refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) (le_trans
      (MeasureTheory.integral_mono_of_nonneg
        (g := fun y => ‖gradient (fun z => Real.exp (s * F z)) x‖ * L) ?_ ?_ ?_) ?_)
    · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
    · exact MeasureTheory.integrable_const _
    · filter_upwards [] with y using
        by
          simpa using abs_real_inner_le_norm (gradient (fun z => Real.exp (s * F z)) x)
            (gradient F (Real.cos θ • x - Real.sin θ • y)) |> le_trans <|
            mul_le_mul_of_nonneg_left (hgrad _) <| norm_nonneg _
    · have h_grad_exp := gradient_exp_smul F hF s x
      simp_all [norm_smul]
      nlinarith [show 0 ≤ |s| * Real.exp (s * F x) * L
        by
          positivity, show 0 ≤ |s| * Real.exp (s * F x) * ‖gradient F x‖ by
            positivity, hgrad x, mul_le_mul_of_nonneg_left (hgrad x) (show 0 ≤ |s| * Real.exp (s
              * F x) by
              positivity)]
  · rw [MeasureTheory.integral_const_mul]
end SYK.GaussianConcentration
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open intervalIntegral
open SYK SYK.GaussianConcentration
variable {ι : Type*} [Fintype ι]
namespace SYK.GaussianConcentration
theorem _root_.solution (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hF : ContDiff ℝ 1 F) (hgrad : ∀ x, ‖gradient F x‖ ≤ L) (s : ℝ) :
    |(∫ x, F x * Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι)
        - (∫ x, F x ∂standardGaussianMeasureOnEuclidean ι)
          * (∫ x, Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι)|
      ≤ L ^ 2 * |s| * (∫ x, Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι) := by
  rw [gaussian_cov_repr F L hL hF hgrad s]
  rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  refine le_trans (MeasureTheory.norm_integral_le_integral_norm (_ : ℝ → ℝ))
    (le_trans (MeasureTheory.integral_mono_of_nonneg
      (g := fun θ => |Real.sin θ| *
        (|s| * L ^ 2 * ∫ x, Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι)) ?_ ?_ ?_) ?_)
  · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
  · exact Continuous.integrableOn_Ioc (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with θ hθ
    simpa only [norm_mul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left
      (gaussian_cov_H_bound F L hL hF hgrad s θ) (abs_nonneg _)
  · rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ hθ => by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
        (by linarith [Real.pi_pos, hθ.2]))],
      ← intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
    norm_num
    ring_nf
    norm_num
end SYK.GaussianConcentration
