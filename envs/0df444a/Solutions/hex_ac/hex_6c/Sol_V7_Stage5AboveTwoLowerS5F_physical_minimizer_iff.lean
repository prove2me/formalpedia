-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.physical_minimizer_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:16:51.968408+00:00
-- url     : https://prove2.me/submissions/882fd3db-069f-4728-9919-53e8c658ccf8

import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
import Mathlib.Data.Real.Pointwise
import Definitions.hex_a0.hex_63.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalAnalytic
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ea.hex_8e.Thm_V7_Stage5AboveTwoLowerS5F_physicalBackward_forward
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
open scoped Pointwise
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (x0 : Point d) {L R rT : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hrT : 0 < rT)
    (bar : PairOracle d) (x : Point d) :
    x ∈ O3.MinimizerSet (physicalOracle x0 L R rT bar).value ↔
      physicalBackward x0 R rT x ∈ O3.MinimizerSet bar.value := by
  let A := L * R ^ (2 : ℕ) / rT ^ (2 : ℕ)
  have hA : 0 < A := by dsimp [A]; positivity
  constructor
  · intro hx z
    have h := hx (physicalForward x0 R rT z)
    change A * bar.value (physicalBackward x0 R rT x) ≤
      A * bar.value (physicalBackward x0 R rT
        (physicalForward x0 R rT z)) at h
    rw [physicalBackward_forward x0 hR hrT] at h
    nlinarith
  · intro hx y
    change A * bar.value (physicalBackward x0 R rT x) ≤
      A * bar.value (physicalBackward x0 R rT y)
    have h := hx (physicalBackward x0 R rT y)
    nlinarith
end V7.Stage5AboveTwoLowerS5F
