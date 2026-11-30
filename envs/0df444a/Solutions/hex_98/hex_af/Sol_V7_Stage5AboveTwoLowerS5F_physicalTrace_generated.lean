-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.physicalTrace_generated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:28:41.900672+00:00
-- url     : https://prove2.me/submissions/cdce0557-8e4c-4c0a-959f-1b4abe97c371

import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
import Theorems.hex_d2.hex_05.Thm_V7_Stage5AboveTwoLowerS5F_physicalForward_backward
import Theorems.hex_49.hex_76.Thm_V7_Stage5AboveTwoLowerS5F_physicalTrace_take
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
theorem _root_.solution (x0 : Point d) {L R rT : ℝ}
    (hR : 0 < R) (hrT : 0 < rT)
    (algorithm : DeterministicExactPairAlgorithm d) (unitTrace : List (Observation d))
    (hgenerated : GeneratedBy
      (normalizedAdversaryAlgorithm x0 L R rT algorithm) 0 unitTrace) :
    GeneratedBy algorithm x0 (physicalTrace x0 L R rT unitTrace) := by
  intro t ht
  have htUnit : t < unitTrace.length := by
    simpa [physicalTrace] using ht
  have hu := hgenerated t htUnit
  have hget : (physicalTrace x0 L R rT unitTrace).get ⟨t, ht⟩ =
      physicalObservation x0 L R rT (unitTrace.get ⟨t, htUnit⟩) := by
    simp [physicalTrace]
  rw [hget]
  change physicalForward x0 R rT (unitTrace.get ⟨t, htUnit⟩).point = _
  rw [hu]
  split_ifs with ht0
  · subst t
    simp [physicalForward]
  · change physicalForward x0 R rT
        (physicalBackward x0 R rT
          (algorithm.nextQuery x0
            ((unitTrace.take t).map (physicalObservation x0 L R rT)))) = _
    rw [physicalForward_backward x0 hR hrT]
    congr 2
    rw [physicalTrace_take]
    rfl
end V7.Stage5AboveTwoLowerS5F
