-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.chargedTrace_generated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:02:21.571105+00:00
-- url     : https://prove2.me/submissions/d2655194-e2b9-4989-965e-fe202f1dcb22

import Definitions.hex_3d.hex_99.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LowerTheorem
import Definitions.hex_1b.hex_b8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LocalTrialAdapter
import Theorems.hex_3e.hex_dc.Thm_V7_Stage5AboveTwoLowerS5F_generatedFrom_action_at
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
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
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (trial : LocalTrial d) (M D eps : ℝ)
    (x0 : Point d) (cached : Observation d) (suffix : List (Observation d))
    (hcached : cached.point = x0)
    (hgen : TrialGeneratedFrom trial (trial.initial M D ⟨cached⟩) suffix) :
    GeneratedBy (chargedTrialAlgorithm p trial M D eps) x0
      (cached :: suffix) := by
  intro t ht
  cases t with
  | zero => simpa using hcached
  | succ k =>
      have hk : k < suffix.length := by simpa using ht
      change (suffix.get ⟨k, hk⟩).point =
        (chargedTrialAlgorithm p trial M D eps).nextQuery x0
          ((cached :: suffix).take (k + 1))
      simp only [chargedTrialAlgorithm, List.take_succ_cons]
      exact (generatedFrom_action_at trial x0 hgen hk).symm
end V7.Stage5AboveTwoLowerS5F
