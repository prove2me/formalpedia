-- Prove2me | solution 2 for Auto.aux_reduction_hzero_orthogonal_dichotomy_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:47:25.636381+00:00
-- url     : https://prove2.me/submissions/055d58eb-eb01-44ae-bcdb-096698ae8776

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
theorem _root_.solution (w0 w1 : ℝ) :
    |w0 - w1| ≤ (2 * Real.sqrt 2) * |Real.sqrt 2 * w1| ∨
      |Real.sqrt 2 * w0| ≤ (2 * Real.sqrt 2) * |w0 + w1| := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqr : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
  by_cases hright : |w0| ≤ 2 * |w0 + w1|
  · right
    rw [abs_mul, abs_of_pos hsqrt]
    have hmul := mul_le_mul_of_nonneg_left hright hsqrt.le
    nlinarith
  · left
    have hmore : 2 * |w0 + w1| < |w0| := lt_of_not_ge hright
    have htri0 : |w0| ≤ |w0 + w1| + |w1| := by
      calc
        |w0| = |(w0 + w1) - w1| := by congr 1; ring
        _ ≤ |w0 + w1| + |-w1| := abs_add_le _ _
        _ = |w0 + w1| + |w1| := by rw [abs_neg]
    have hsmall : |w0 + w1| < |w1| := by linarith
    have htri1 : |w0 - w1| ≤ |w0 + w1| + 2 * |w1| := by
      calc
        |w0 - w1| = |(w0 + w1) - 2 * w1| := by congr 1; ring
        _ = |(w0 + w1) + (-(2 * w1))| := by congr 1
        _ ≤ |w0 + w1| + |-(2 * w1)| := abs_add_le _ _
        _ = |w0 + w1| + 2 * |w1| := by rw [abs_neg, abs_mul]; norm_num
    have hbound : |w0 - w1| ≤ 4 * |w1| := by nlinarith [abs_nonneg w1]
    calc
      |w0 - w1| ≤ 4 * |w1| := hbound
      _ = (2 * Real.sqrt 2) * |Real.sqrt 2 * w1| := by
        rw [abs_mul, abs_of_pos hsqrt]
        nlinarith
end Auto
