-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.sigma_step_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:16:55.857787+00:00
-- url     : https://prove2.me/submissions/0ddee029-1f20-4a12-a2f0-baedc14b146d

import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_90.hex_f5.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_exists_unused_max_coordinate
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_4d.hex_59.Thm_V7_Stage5AboveTwoLowerS5F_prefix_sigma_getD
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
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_succ
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_zero



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (P : PrefixParameters p d T) {t : ℕ} (ht : t < T) :
    (∀ s < t, sigma P s ≠ sigma P t) ∧
      (sigma P t).val < T ∧
      ∀ j : Fin d, j.val < T → (∀ s < t, sigma P s ≠ j) →
        |query P t j| ≤ |query P t (sigma P t)| := by
  have hchoose := Classical.choose_spec
    (exists_unused_max_coordinate P.T_le_d ht
      (priorSigma P (prefixState P t)) (query P t))
  have hsigma : sigma P t = Classical.choose
      (exists_unused_max_coordinate P.T_le_d ht
        (priorSigma P (prefixState P t)) (query P t)) := by
    simp [sigma, stepSigma, ht, query]
  rw [hsigma]
  refine ⟨?_, hchoose.1, ?_⟩
  · intro s hs
    rw [← prefix_sigma_getD (P := P) hs]
    exact hchoose.2.1 s hs
  · intro j hj hunused
    apply hchoose.2.2 j hj
    intro s hs
    change (prefixState P t).sigmaPrefix.getD s (firstCoordinate P) ≠ j
    rw [prefix_sigma_getD (P := P) hs]
    exact hunused s hs
end V7.Stage5AboveTwoLowerS5F
