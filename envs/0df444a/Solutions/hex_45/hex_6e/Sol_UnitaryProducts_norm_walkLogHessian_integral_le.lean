-- Prove2me | solution 1 for UnitaryProducts.norm_walkLogHessian_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:36.203446+00:00
-- url     : https://prove2.me/submissions/379ac067-d607-4705-bce6-b3c0559c2c52

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_7f.hex_64.Thm_UnitaryProducts_norm_walkLogHessian_integrand_le
public import Theorems.hex_93.hex_70.Thm_UnitaryProducts_walkLogDenom_pos

set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
open MeasureTheory
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts
theorem _root_.solution (V D E : 𝕄) {c : ℝ}
    (hc0 : -1 < c) (hc1 : c ≤ 1)
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, ‖walkLogResolvent V t‖ ≤
      (Real.sqrt (1 - 2 * t * (1 - t) * (1 - c)))⁻¹) :
    ‖∫ t : ℝ in (0 : ℝ)..1,
      walkLogResolvent V t * E * walkLogResolvent V t -
        (2 * t) • (walkLogResolvent V t * D * walkLogResolvent V t * D * walkLogResolvent V t)‖ ≤
      (∫ t : ℝ in (0 : ℝ)..1, ((Real.sqrt (1 - 2 * t * (1 - t) * (1 - c)))⁻¹) ^ 2) * ‖E‖ +
      (∫ t : ℝ in (0 : ℝ)..1,
        (2 * t) * ((Real.sqrt (1 - 2 * t * (1 - t) * (1 - c)))⁻¹) ^ 3) * ‖D‖ ^ 2 := by
  let r : ℝ → ℝ := fun t ↦ (Real.sqrt (1 - 2 * t * (1 - t) * (1 - c)))⁻¹
  have hr : Continuous r :=
    Continuous.inv₀ ((by fun_prop : Continuous (fun t : ℝ ↦ 1 - 2 * t * (1 - t) * (1 - c))).sqrt)
      fun t ↦ (Real.sqrt_pos.mpr (walkLogDenom_pos (t := t) hc0 hc1)).ne'
  have h1 : IntervalIntegrable (fun t ↦ r t ^ 2 * ‖E‖) volume 0 1 :=
    ((hr.pow 2).mul continuous_const).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t ↦ (2 * t) * r t ^ 3 * ‖D‖ ^ 2) volume 0 1 :=
    (((continuous_const.mul continuous_id).mul (hr.pow 3)).mul
      continuous_const).intervalIntegrable 0 1
  calc
    _ ≤ ∫ t : ℝ in (0 : ℝ)..1, r t ^ 2 * ‖E‖ + (2 * t) * r t ^ 3 * ‖D‖ ^ 2 := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1) _ (h1.add h2)
      exact Filter.Eventually.of_forall fun t ht ↦
        norm_walkLogHessian_integrand_le (walkLogResolvent V t) D E ht.1.le
          (hZ t ⟨ht.1.le, ht.2⟩)
    _ = _ := by
      rw [intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
end UnitaryProducts
