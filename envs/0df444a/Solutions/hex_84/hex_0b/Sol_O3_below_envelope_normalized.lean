-- Prove2me | solution 1 for O3.below_envelope_normalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:37.819652+00:00
-- url     : https://prove2.me/submissions/1f701daf-d009-47e6-a59a-8b50c649f3b9

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
import Theorems.hex_fb.hex_c5.Thm_O3_conditionBar_nonneg
import Theorems.hex_64.hex_ed.Thm_O3_log_exp_one_add_conditionBar_ge_one
import Theorems.hex_1d.hex_81.Thm_O3_belowWeight_four_condition_le
import Theorems.hex_9b.hex_14.Thm_O3_anchorPrefixConstant_pos

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p)
    {pre total A : ℝ} (hA : 0 ≤ A)
    (henvelope : total ≤ pre + A * belowWrapperWeight (4 * P.condition))
    (hprefix : pre ≤ anchorPrefixConstant *
      Real.log (Real.exp 1 + P.L / P.M0)) :
    total ≤ (anchorPrefixConstant + 4 * A) *
        (P.conditionBar ^ (1 / 2 : ℝ)) *
          Real.log (Real.exp 1 + P.conditionBar) +
      (anchorPrefixConstant + 4 * A) *
        Real.log (Real.exp 1 + P.L / P.M0) := by
  have hw := belowWeight_four_condition_le P
  have hsqrt : P.conditionBar ^ (1 / 2 : ℝ) = Real.sqrt P.conditionBar := by
    rw [Real.sqrt_eq_rpow]
  have hmain : 0 ≤ P.conditionBar ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (conditionBar_nonneg P) _
  have hbarlog : 0 ≤ Real.log (Real.exp 1 + P.conditionBar) :=
    zero_le_one.trans (log_exp_one_add_conditionBar_ge_one P)
  have hoverlog : 0 ≤ Real.log (Real.exp 1 + P.L / P.M0) := by
    apply Real.log_nonneg
    have : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hx : 0 ≤ P.L / P.M0 :=
      div_nonneg P.L_pos.le P.secant.2.2.2.le
    linarith
  have hAw := mul_le_mul_of_nonneg_left hw hA
  unfold belowWrapperWeight at hAw
  rw [← hsqrt] at hAw
  have hAC : 0 ≤ anchorPrefixConstant := anchorPrefixConstant_pos.le
  calc
    total ≤ pre + A * belowWrapperWeight (4 * P.condition) := henvelope
    _ ≤ anchorPrefixConstant * Real.log (Real.exp 1 + P.L / P.M0) +
        A * (4 * (P.conditionBar ^ (1 / 2 : ℝ) *
          Real.log (Real.exp 1 + P.conditionBar))) := add_le_add hprefix hAw
    _ ≤ (anchorPrefixConstant + 4 * A) *
          P.conditionBar ^ (1 / 2 : ℝ) *
            Real.log (Real.exp 1 + P.conditionBar) +
        (anchorPrefixConstant + 4 * A) *
          Real.log (Real.exp 1 + P.L / P.M0) := by
      have hex1 := mul_nonneg hAC (mul_nonneg hmain hbarlog)
      have hex2 := mul_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA) hoverlog
      nlinarith
end O3
