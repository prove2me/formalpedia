-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_centeredRemainder_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:25:36.090481+00:00
-- url     : https://prove2.me/submissions/805dfb0d-3c69-49da-9fef-7b0fb50e076d

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_53.hex_56.Thm_UnitaryProducts_PaperProof_continuous_centeredPrimitive
public import Theorems.hex_54.hex_c1.Thm_UnitaryProducts_PaperProof_norm_centeredPrimitive_le
public import Theorems.hex_1b.hex_51.Thm_UnitaryProducts_PaperProof_integral_abs_centered_half

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄) :
    ‖centeredRemainder Ω D‖ ≤ ‖D‖ / 4 := by
  rw [centeredRemainder, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)).trans ?_
  have hbound := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    ((continuous_centeredPrimitive Ω D).norm.intervalIntegrable _ _)
    ((continuous_abs.mul continuous_const).intervalIntegrable _ _)
    (fun τ _ ↦ norm_centeredPrimitive_le hΩ D τ)
  refine hbound.trans_eq ?_
  change (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |τ| * ‖D‖) = ‖D‖ / 4
  rw [intervalIntegral.integral_mul_const, integral_abs_centered_half]
  ring
end UnitaryProducts.PaperProof
