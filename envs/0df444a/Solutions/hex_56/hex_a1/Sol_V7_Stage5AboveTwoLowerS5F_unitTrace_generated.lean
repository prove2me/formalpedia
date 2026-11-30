-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.unitTrace_generated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:58:55.451733+00:00
-- url     : https://prove2.me/submissions/88987fdf-d246-4aed-905f-32e77693d5e3

import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
import Theorems.hex_44.hex_da.Thm_V7_Stage5AboveTwoLowerS5F_completed_partial_map_eq
import Theorems.hex_92.hex_c6.Thm_V7_Stage5AboveTwoLowerS5F_unitTrace_take
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_86.hex_4f.Thm_V7_Stage5AboveTwoLowerS5F_query_chronology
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
theorem _root_.solution {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d) :
    GeneratedBy algorithm 0 (unitTrace p d T algorithm hT hTd) := by
  intro t ht
  have htT : t < T := by
    simpa [unitTrace] using ht
  let P := unitParameters p d T algorithm hT hTd
  let data := unitCompletionData p d T algorithm hT hTd
  have hget : ((unitTrace p d T algorithm hT hTd).get ⟨t, ht⟩).point =
      data.queries t := by
    simp [unitTrace, data, htT, O3.PairOracle.observe]
  rw [hget]
  change query P t = if t = 0 then 0 else
    algorithm.nextQuery 0 ((unitTrace p d T algorithm hT hTd).take t)
  rw [query_chronology]
  congr 2
  rw [unitTrace_take algorithm hT hTd (Nat.le_of_lt htT)]
  simpa [P, data, unitCompletionData, completionData] using
    (completed_partial_map_eq algorithm hp hd hT hTd (Nat.le_of_lt htT)).symm
end V7.Stage5AboveTwoLowerS5F
