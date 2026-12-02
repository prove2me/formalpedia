-- Prove2me | solution 1 for UnitaryProducts.norm_walkLogHessian_integrand_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:13.922526+00:00
-- url     : https://prove2.me/submissions/05bdedd7-26b1-4746-81aa-e2552e9d99af

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian

set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
omit [CompleteSpace A]
namespace UnitaryProducts
theorem _root_.solution (Z D E : A) {t q : ℝ} (ht : 0 ≤ t) (hZ : ‖Z‖ ≤ q) :
    ‖Z * E * Z - (2 * t) • (Z * D * Z * D * Z)‖ ≤
      q ^ 2 * ‖E‖ + (2 * t) * q ^ 3 * ‖D‖ ^ 2 := by
  have hq : 0 ≤ q := (norm_nonneg _).trans hZ
  have h2 (E : A) : ‖Z * E * Z‖ ≤ q ^ 2 * ‖E‖ := by
    calc ‖Z * E * Z‖ ≤ q * ‖E‖ * q := norm_mul_le_of_le (norm_mul_le_of_le hZ le_rfl) hZ
      _ = _ := by ring
  have h3 : ‖Z * D * Z * D * Z‖ ≤ q ^ 3 * ‖D‖ ^ 2 := by
    calc ‖Z * D * Z * D * Z‖ ≤ ‖Z * D * Z‖ * ‖D‖ * ‖Z‖ := norm_mul₃_le
      _ ≤ q ^ 2 * ‖D‖ * ‖D‖ * q := by gcongr; exact h2 D
      _ = _ := by ring
  calc
    _ ≤ ‖Z * E * Z‖ + ‖(2 * t) • (Z * D * Z * D * Z)‖ := norm_sub_le _ _
    _ = ‖Z * E * Z‖ + (2 * t) * ‖Z * D * Z * D * Z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) ht)]
    _ ≤ q ^ 2 * ‖E‖ + (2 * t) * (q ^ 3 * ‖D‖ ^ 2) :=
      add_le_add (h2 E) (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) ht))
    _ = _ := by ring
end UnitaryProducts
