-- Prove2me | solution 1 for V7.aboveLowerOptimizerRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:11.126737+00:00
-- url     : https://prove2.me/submissions/5b485d51-42ca-4e72-8110-0228c5c2d750

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_6f.hex_8d.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_minimizerDistance_range
import Theorems.hex_8e.hex_24.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completion_minimizerDistance_eq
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



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
namespace _root_.V7
theorem _root_.solution : AboveLowerOptimizerRadiusStatement := by
  intro p hp d T hd hT hTd kernel hkernel
  by_cases hex : ∃ data : LowerObjectiveData p d T,
      data.kernel = kernel ∧ LowerObjectiveAssumptions data
  · let data₀ := Classical.choose hex
    have hdata₀ := Classical.choose_spec hex
    let rT := minimizerDistance p data₀.completedOracle data₀.x0
    have hrange := minimizerDistance_range data₀ hp hdata₀.2
    refine ⟨rT, hrange.1, hrange.2, ?_⟩
    intro data hdataKernel hassum
    dsimp [rT]
    exact completion_minimizerDistance_eq data₀ data hp hdata₀.2 hassum
      (hdata₀.1.trans hdataKernel.symm)
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    intro data hdataKernel hassum
    exact (hex ⟨data, hdataKernel, hassum⟩).elim
end _root_.V7
end V7.Stage5AboveTwoLowerS5A2Envelope
