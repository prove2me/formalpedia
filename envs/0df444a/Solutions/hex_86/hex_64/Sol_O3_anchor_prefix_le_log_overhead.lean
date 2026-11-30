-- Prove2me | solution 1 for O3.anchor_prefix_le_log_overhead
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:23.398082+00:00
-- url     : https://prove2.me/submissions/da85eb6e-9a1d-412d-b94d-83f45065374e

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
import Theorems.hex_af.hex_43.Thm_O3_anchor_ceiling_le_log_overhead
import Theorems.hex_49.hex_ef.Thm_O3_admissible_M0_le_L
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
    {observations : OracleTrace d}
    (hcount : observations.length ≤
      1 + Nat.ceil (Real.logb 2 (P.L / P.M0))) :
    ((1 + observations.length : ℕ) : ℝ) ≤
      anchorPrefixConstant * Real.log (Real.exp 1 + P.L / P.M0) := by
  have hanchor := anchor_ceiling_le_log_overhead P.secant.2.2.2
    (admissible_M0_le_L P)
  have hx : 1 ≤ P.L / P.M0 :=
    (le_div_iff₀ P.secant.2.2.2).2 (by simpa using admissible_M0_le_L P)
  have hlog : 1 ≤ Real.log (Real.exp 1 + P.L / P.M0) := by
    calc
      1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log (Real.exp 1 + P.L / P.M0) :=
        Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1)
          (add_pos (Real.exp_pos 1) (zero_lt_one.trans_le hx)) (by linarith)
  have hcountReal : ((observations.length : ℕ) : ℝ) ≤
      (1 + Nat.ceil (Real.logb 2 (P.L / P.M0)) : ℕ) := by exact_mod_cast hcount
  unfold anchorPrefixConstant
  norm_num at hcountReal hanchor ⊢
  nlinarith
end O3
