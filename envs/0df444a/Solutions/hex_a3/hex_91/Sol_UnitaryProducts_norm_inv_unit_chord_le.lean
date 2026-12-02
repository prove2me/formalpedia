-- Prove2me | solution 1 for UnitaryProducts.norm_inv_unit_chord_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:25.861417+00:00
-- url     : https://prove2.me/submissions/13a9af8b-1373-4c86-b04c-de48737fb3aa

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_34.hex_8d.Thm_UnitaryProducts_norm_sq_unit_chord
public import Theorems.hex_93.hex_70.Thm_UnitaryProducts_walkLogDenom_pos

set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts
theorem _root_.solution {z : ℂ} (hz : ‖z‖ = 1) {c t : ℝ}
    (hc0 : -1 < c) (hc1 : c ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hzre : c ≤ z.re) :
    ‖(1 + t • (z - 1))⁻¹‖ ≤
      (Real.sqrt (1 - 2 * t * (1 - t) * (1 - c)))⁻¹ := by
  have hq := walkLogDenom_pos (t := t) hc0 hc1
  have hmul := mul_le_mul_of_nonneg_left hzre
    (mul_nonneg (mul_nonneg two_pos.le ht.1) (sub_nonneg.mpr ht.2))
  have hsq : 1 - 2 * t * (1 - t) * (1 - c) ≤ ‖1 + t • (z - 1)‖ ^ 2 := by
    rw [norm_sq_unit_chord z hz t]
    linear_combination hmul
  have hnorm : Real.sqrt (1 - 2 * t * (1 - t) * (1 - c)) ≤
      ‖1 + t • (z - 1)‖ :=
    (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, hsq⟩
  rw [norm_inv]
  exact (inv_le_inv₀ ((Real.sqrt_pos.mpr hq).trans_le hnorm)
    (Real.sqrt_pos.mpr hq)).mpr hnorm
end UnitaryProducts
