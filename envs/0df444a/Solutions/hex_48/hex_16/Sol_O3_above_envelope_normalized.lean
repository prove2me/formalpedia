-- Prove2me | solution 1 for O3.above_envelope_normalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:40.609637+00:00
-- url     : https://prove2.me/submissions/980fc6e6-070e-4635-a9aa-7f33906c6fd4

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
import Theorems.hex_fb.hex_c5.Thm_O3_conditionBar_nonneg
import Theorems.hex_5b.hex_95.Thm_O3_four_mul_rpow_le_conditionBar_rpow
import Theorems.hex_9b.hex_14.Thm_O3_anchorPrefixConstant_pos
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_aa.hex_24.Thm_O3_aboveAccumulatedWeight_zero
import Theorems.hex_6f.hex_da.Thm_O3_aboveLevel_zero
import Theorems.hex_f4.hex_0d.Thm_O3_abovePhaseTrace_length
import Theorems.hex_7e.hex_5b.Thm_O3_aboveRestartTrace_length
import Theorems.hex_69.hex_64.Thm_O3_belowPhaseTrace_length
import Theorems.hex_5a.hex_0e.Thm_O3_belowWeightIncrement_zero
import Theorems.hex_83.hex_05.Thm_O3_belowWeight_one
import Theorems.hex_06.hex_1c.Thm_O3_belowWeight_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.aboveAccumulatedWeight_zero
attribute [local simp] O3.aboveLevel_zero
attribute [local simp] O3.abovePhaseTrace_length
attribute [local simp] O3.aboveRestartTrace_length
attribute [local simp] O3.belowPhaseTrace_length
attribute [local simp] O3.belowWeightIncrement_zero
attribute [local simp] O3.belowWeight_one
attribute [local simp] O3.belowWeight_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p)
    {a pre total A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (henvelope : total ≤ pre + A * aboveWrapperWeight a (4 * P.condition))
    (hprefix : pre ≤ anchorPrefixConstant *
      Real.log (Real.exp 1 + P.L / P.M0)) :
    total ≤ (anchorPrefixConstant + 4 ^ a * A) * P.conditionBar ^ a +
      (anchorPrefixConstant + 4 ^ a * A) *
        Real.log (Real.exp 1 + P.L / P.M0) := by
  have hw : aboveWrapperWeight a (4 * P.condition) ≤
      4 ^ a * P.conditionBar ^ a := by
    simpa [aboveWrapperWeight] using four_mul_rpow_le_conditionBar_rpow P ha
  have hpow : 0 ≤ P.conditionBar ^ a := Real.rpow_nonneg (conditionBar_nonneg P) _
  have hfour : 0 ≤ (4 : ℝ) ^ a := Real.rpow_nonneg (by norm_num) _
  have hoverlog : 0 ≤ Real.log (Real.exp 1 + P.L / P.M0) := by
    apply Real.log_nonneg
    have : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hx : 0 ≤ P.L / P.M0 :=
      div_nonneg P.L_pos.le P.secant.2.2.2.le
    linarith
  have hAw := mul_le_mul_of_nonneg_left hw hA
  have hAC : 0 ≤ anchorPrefixConstant := anchorPrefixConstant_pos.le
  calc
    total ≤ pre + A * aboveWrapperWeight a (4 * P.condition) := henvelope
    _ ≤ anchorPrefixConstant * Real.log (Real.exp 1 + P.L / P.M0) +
        A * ((4 : ℝ) ^ a * P.conditionBar ^ a) := add_le_add hprefix hAw
    _ ≤ (anchorPrefixConstant + (4 : ℝ) ^ a * A) * P.conditionBar ^ a +
        (anchorPrefixConstant + (4 : ℝ) ^ a * A) *
          Real.log (Real.exp 1 + P.L / P.M0) := by
      have hex1 := mul_nonneg hAC hpow
      have hex2 := mul_nonneg (mul_nonneg hfour hA) hoverlog
      nlinarith
end O3
