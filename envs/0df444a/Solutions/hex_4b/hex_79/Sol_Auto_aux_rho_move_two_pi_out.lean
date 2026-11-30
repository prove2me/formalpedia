-- Prove2me | solution 1 for Auto.aux_rho_move_two_pi_out
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:37:33.346344+00:00
-- url     : https://prove2.me/submissions/023c403b-4b8e-49d7-8a05-257357d8deba

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {A lambda y B : ℝ}
    (hA : 0 ≤ A) (_hlambda : 0 < lambda) (hB : 0 ≤ B) :
    A * min 1 (2 * Real.pi * lambda⁻¹ * |y|) * B ≤
      (2 * Real.pi * A) * min 1 (lambda⁻¹ * |y|) * B := by
  have hmin : min 1 (2 * Real.pi * (lambda⁻¹ * |y|)) ≤
      2 * Real.pi * min 1 (lambda⁻¹ * |y|) := by
    have hpi : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    by_cases h : 1 ≤ lambda⁻¹ * |y|
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by nlinarith)
    · have h' : lambda⁻¹ * |y| ≤ 1 := le_of_not_ge h
      rw [min_eq_right h']
      exact min_le_right _ _
  calc
    A * min 1 (2 * Real.pi * lambda⁻¹ * |y|) * B =
        A * min 1 (2 * Real.pi * (lambda⁻¹ * |y|)) * B := by ring_nf
    _ ≤ A * (2 * Real.pi * min 1 (lambda⁻¹ * |y|)) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hA) hB
    _ = (2 * Real.pi * A) * min 1 (lambda⁻¹ * |y|) * B := by ring
end Auto
