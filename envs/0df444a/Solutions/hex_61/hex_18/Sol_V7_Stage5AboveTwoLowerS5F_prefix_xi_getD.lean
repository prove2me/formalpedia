-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.prefix_xi_getD
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:56:30.373817+00:00
-- url     : https://prove2.me/submissions/187e9158-52ba-4455-97a3-6a7d4e8f6211

import Definitions.hex_d8.hex_70.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PhysicalLower
import Definitions.hex_18.hex_ea.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixState
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_84.hex_d8.Thm_V7_Stage5AboveTwoLowerS5F_prefix_lengths
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply


attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_zero
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_succ

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution {P : PrefixParameters p d T} {s t : ℕ} (hst : s < t) :
    (prefixState P t).xiPrefix.getD s 0 = xi P s := by
  induction t generalizing s with
  | zero => omega
  | succ t ih =>
      rw [prefixState_succ]
      simp only [advance]
      by_cases hst' : s < t
      · have hslen : s < (prefixState P t).xiPrefix.length := by
          simpa [(prefix_lengths P t).2.1] using hst'
        rw [List.getD_append _ _ _ _ hslen]
        exact ih hst'
      · have hstEq : s = t := by omega
        subst s
        have hlen := (prefix_lengths P t).2.1
        rw [List.getD_append_right _ _ _ _ hlen.le]
        rw [hlen]
        simp [xi]
end V7.Stage5AboveTwoLowerS5F
