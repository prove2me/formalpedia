-- Prove2me | solution 1 for Auto.aux_reduction_hzero_u1_slots_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:48:53.593001+00:00
-- url     : https://prove2.me/submissions/edaa108c-e44e-492b-bb5a-d3a74b89c70b

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_0f.hex_b8.Thm_Auto_aux_reduction_W_one_coordinates
public import Theorems.hex_7a.hex_06.Thm_Auto_aux_reduction_hzero_sum_fin8
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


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
    (hqu : q.orientation = 1) :
    scaledBracketBumpReal (7 / 6 : ℝ)
        (max (D.a (j - 1)) (q.left j)) (Real.sqrt 2 * w0) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
    scaledBracketBumpReal (7 / 6 : ℝ)
        (max (D.a j) (q.left j)) (Real.sqrt 2 * w0) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) ≤
      ∑ slot : Fin 8,
        aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by
  have hleft : 0 < q.left j := q.left_spaced j |>.1
  have hright : 0 < q.right j := q.right_spaced j |>.1
  have hpad : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) (q.left j)
      (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) :=
    mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hleft)
      (aux_scaledBracketBumpReal_nonneg _ _ _ hright)
  rw [aux_reduction_hzero_sum_fin8]
  have hW1 := aux_reduction_W_one_coordinates w0 w1
  simp [aux_reductionBracketTerm, aux_reductionBracketScales,
    aux_reductionBracketOrientation, aux_reductionBracketPrev,
    aux_reductionBracketMax, hqu, hW1]
  nlinarith
end Auto
