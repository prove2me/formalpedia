-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.physical_charged_run
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:06:18.438167+00:00
-- url     : https://prove2.me/submissions/77449f3b-8dba-4232-ad5c-e7f1606287df

import Definitions.hex_74.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5F_RateAlgebra
import Definitions.hex_3d.hex_99.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LowerTheorem
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_1a.hex_4a.Thm_V7_Stage5AboveTwoLowerS5F_physicalTrace_exact
import Theorems.hex_98.hex_af.Thm_V7_Stage5AboveTwoLowerS5F_physicalTrace_generated
import Theorems.hex_7d.hex_f2.Thm_V7_Stage5AboveTwoLowerS5F_physicalTrace_head_point
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_15.hex_db.Thm_V7_Stage5AboveTwoLowerS5F_unitTrace_exact
import Theorems.hex_56.hex_a1.Thm_V7_Stage5AboveTwoLowerS5F_unitTrace_generated
import Theorems.hex_c0.hex_e2.Thm_V7_Stage5AboveTwoLowerS5F_unitTrace_head_point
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
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d)
    (x0 : Point d) {L R rT : ℝ} (hR : 0 < R) (hrT : 0 < rT) :
    let normAlg := normalizedAdversaryAlgorithm x0 L R rT algorithm
    let data := unitObjectiveData p d T normAlg hT hTd
    let trace := physicalTrace x0 L R rT (unitTrace p d T normAlg hT hTd)
    ChargedKnownParameterRun algorithm x0
      (physicalOracle x0 L R rT data.completedOracle) trace := by
  dsimp only
  let normAlg := normalizedAdversaryAlgorithm x0 L R rT algorithm
  let barTrace := unitTrace p d T normAlg hT hTd
  let data := unitObjectiveData p d T normAlg hT hTd
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact physicalTrace_generated x0 hR hrT algorithm barTrace
      (unitTrace_generated normAlg hp hd hT hTd)
  · exact physicalTrace_exact x0 hR hrT data.completedOracle barTrace
      (unitTrace_exact normAlg hT hTd)
  · intro hnil
    have hlen := congrArg List.length hnil
    simp [physicalTrace, barTrace, unitTrace] at hlen
    omega
  · exact physicalTrace_head_point x0 barTrace
      (unitTrace_head_point normAlg hT hTd)
end V7.Stage5AboveTwoLowerS5F
