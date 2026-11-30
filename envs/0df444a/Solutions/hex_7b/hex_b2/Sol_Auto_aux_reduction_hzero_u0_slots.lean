-- Prove2me | solution 1 for Auto.aux_reduction_hzero_u0_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:47:53.193015+00:00
-- url     : https://prove2.me/submissions/c8025d47-2a0d-4f32-8501-e02f3a1d8e18

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_75.hex_d4.Thm_Auto_aux_reduction_W_zero_coordinates
public import Theorems.hex_0f.hex_b8.Thm_Auto_aux_reduction_W_one_coordinates
public import Theorems.hex_7a.hex_06.Thm_Auto_aux_reduction_hzero_sum_fin8

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ)
    (hqu : q.orientation = 0) :
    (∑ slot : Fin 8,
      aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1)) =
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a (j - 1)) (q.left j)) (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w0 + w1) +
      scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a (j - 1)) (q.right j)) (w0 + w1) +
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a (j - 1)) (q.left j)) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a (j - 1)) (q.right j)) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * w1) +
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a j) (q.left j)) (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w0 + w1) +
      scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w0 - w1) *
        scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a j) (q.right j)) (w0 + w1) +
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a j) (q.left j)) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
      scaledBracketBumpReal (7 / 6 : ℝ)
          (max (D.a j) (q.right j)) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * w1) := by
  rw [aux_reduction_hzero_sum_fin8]
  have hW0 := aux_reduction_W_zero_coordinates w0 w1
  have hW1 := aux_reduction_W_one_coordinates w0 w1
  simp [aux_reductionBracketTerm, aux_reductionBracketScales,
    aux_reductionBracketOrientation, aux_reductionBracketPrev,
    aux_reductionBracketMax, hqu, hW0, hW1]
end Auto
