-- Prove2me | solution 1 for O3.anchor_ceiling_le_log_overhead
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:51:09.779259+00:00
-- url     : https://prove2.me/submissions/ae5fe0ce-dcb0-4b23-a914-0e31067f147e

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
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
theorem _root_.solution {L M0 : ℝ}
    (hM0 : 0 < M0) (hM0L : M0 ≤ L) :
    (1 + Nat.ceil (Real.logb 2 (L / M0)) : ℕ) ≤
      anchorLogConstant * Real.log (Real.exp 1 + L / M0) := by
  have hx : 1 ≤ L / M0 := (le_div_iff₀ hM0).2 (by simpa using hM0L)
  have hxpos : 0 < L / M0 := zero_lt_one.trans_le hx
  have hlogx : 0 ≤ Real.log (L / M0) := Real.log_nonneg hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : 0 ≤ Real.logb 2 (L / M0) := by
    rw [Real.logb]
    positivity
  have hceil := Nat.ceil_lt_add_one hlogb
  have hnat : ((1 + Nat.ceil (Real.logb 2 (L / M0)) : ℕ) : ℝ) ≤
      2 + Real.logb 2 (L / M0) := by
    norm_num
    linarith
  have hlogmono : Real.log (L / M0) ≤
      Real.log (Real.exp 1 + L / M0) := by
    exact Real.strictMonoOn_log.monotoneOn hxpos
      (add_pos (Real.exp_pos 1) hxpos)
      (by linarith [Real.exp_pos (1 : ℝ)])
  have hone := show 1 ≤ Real.log (Real.exp 1 + L / M0) by
    calc
      1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log (Real.exp 1 + L / M0) :=
        Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1)
          (add_pos (Real.exp_pos 1) hxpos)
          (by linarith)
  rw [Real.logb] at hnat
  unfold anchorLogConstant
  have hdiv : Real.log (L / M0) / Real.log 2 ≤
      (1 / Real.log 2) * Real.log (Real.exp 1 + L / M0) := by
    rw [div_eq_mul_inv, one_div]
    rw [mul_comm (Real.log (L / M0))]
    exact mul_le_mul_of_nonneg_left hlogmono (inv_nonneg.mpr hlog2.le)
  norm_num at hnat ⊢
  have hlogOverhead : 0 ≤ Real.log (Real.exp 1 + L / M0) :=
    zero_le_one.trans hone
  rw [Real.logb] at ⊢
  calc
    (1 : ℝ) + Nat.ceil (Real.log (L / M0) / Real.log 2)
        ≤ 2 + Real.log (L / M0) / Real.log 2 := hnat
    _ ≤ 2 * Real.log (Real.exp 1 + L / M0) +
          (1 / Real.log 2) * Real.log (Real.exp 1 + L / M0) := by
      nlinarith
    _ = (2 + (Real.log 2)⁻¹) *
          Real.log (Real.exp 1 + L / M0) := by ring
end O3
