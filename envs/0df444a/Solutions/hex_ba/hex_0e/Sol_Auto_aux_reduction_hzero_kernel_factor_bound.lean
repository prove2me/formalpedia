-- Prove2me | solution 1 for Auto.aux_reduction_hzero_kernel_factor_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:49:30.099163+00:00
-- url     : https://prove2.me/submissions/5bae3ee7-0686-407f-99f9-4b60d0849da3

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_0f.hex_b8.Thm_Auto_aux_reduction_W_one_coordinates
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (q : ReductionScaleTriple a) (j : ℤ) (w1 p : ℝ) :
    scaledBracketBumpReal (3 / 2 : ℝ) (q.left j)
        ((W q.orientation (-w1 - p, w1 - p)).1) *
      scaledBracketBumpReal (3 / 2 : ℝ) (q.right j)
        ((W q.orientation (-w1 - p, w1 - p)).2) ≤
      aux_reduction_hzero_kernel_factor q j w1 p := by
  have ht0 : 0 < q.left j := q.left_spaced j |>.1
  have ht1 : 0 < q.right j := q.right_spaced j |>.1
  by_cases hq : q.orientation = 0
  · rw [show W q.orientation (-w1 - p, w1 - p) = (-w1 - p, w1 - p) by
      rw [hq]
      simp [W], aux_reduction_hzero_kernel_factor, if_pos hq]
    have h0 := aux_scaledBracketBumpReal_exponent_reduce
      (7 / 6 : ℝ) (3 / 2 : ℝ) (q.left j) (-w1 - p) ht0 (by norm_num)
    have h1 := aux_scaledBracketBumpReal_exponent_reduce
      (7 / 6 : ℝ) (3 / 2 : ℝ) (q.right j) (w1 - p) ht1 (by norm_num)
    calc
      scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) (w1 - p) ≤
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (-w1 - p) *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p) :=
        mul_le_mul h0 h1
          (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
          (aux_scaledBracketBumpReal_nonneg _ _ _ ht0)
      _ = scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p) := by
        rw [show -w1 - p = -(w1 + p) by ring, aux_scaledBracketBumpReal_neg]
  · have hq1 : q.orientation = 1 := by omega
    rw [show W q.orientation (-w1 - p, w1 - p) =
        (-Real.sqrt 2 * p, Real.sqrt 2 * w1) by
      rw [hq1]
      calc
        W 1 (-w1 - p, w1 - p) = W 1 ((-p) - w1, (-p) + w1) := by
          congr 1; ring_nf
        _ = (Real.sqrt 2 * (-p), Real.sqrt 2 * w1) :=
          aux_reduction_W_one_coordinates (-p) w1
        _ = (-Real.sqrt 2 * p, Real.sqrt 2 * w1) := by
          congr 1; ring,
      aux_reduction_hzero_kernel_factor, if_neg hq]
    have h0 := aux_scaledBracketBumpReal_exponent_reduce
      (7 / 6 : ℝ) (3 / 2 : ℝ) (q.left j) (-Real.sqrt 2 * p) ht0 (by norm_num)
    have h1 := aux_scaledBracketBumpReal_exponent_reduce
      (7 / 6 : ℝ) (3 / 2 : ℝ) (q.right j) (Real.sqrt 2 * w1) ht1 (by norm_num)
    calc
      scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) (-Real.sqrt 2 * p) *
          scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) (Real.sqrt 2 * w1) ≤
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (-Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) :=
        mul_le_mul h0 h1
          (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
          (aux_scaledBracketBumpReal_nonneg _ _ _ ht0)
      _ = scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) := by
        rw [show -Real.sqrt 2 * p = -(Real.sqrt 2 * p) by ring,
          aux_scaledBracketBumpReal_neg]
end Auto
