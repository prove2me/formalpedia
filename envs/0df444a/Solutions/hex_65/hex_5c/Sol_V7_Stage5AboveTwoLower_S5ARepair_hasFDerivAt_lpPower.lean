-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.hasFDerivAt_lpPower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:06:50.325279+00:00
-- url     : https://prove2.me/submissions/be4a1dd0-7893-4b62-ba00-5151d6c1271f

import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Definitions.hex_f9.hex_d9.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {r : ℝ} (hr : 1 < r) (x : Point d) :
    HasFDerivAt (O3.lpPower r) (lpPowerFDeriv r x) x := by
  let coordDeriv (i : Fin d) : Point d →L[ℝ] ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ
      (r * O3.Experimental.scalarJ r (x i))).comp
        (ContinuousLinearMap.proj i : Point d →L[ℝ] ℝ)
  have hcoord (i : Fin d) : HasFDerivAt
      (fun y : Point d ↦ |y i| ^ r) (coordDeriv i) x := by
    have hs := hasDerivAt_abs_rpow (x i) hr
    have hs' : HasDerivAt (fun u : ℝ ↦ |u| ^ r)
        (r * O3.Experimental.scalarJ r (x i)) (x i) := by
      apply hs.congr_deriv
      unfold O3.Experimental.scalarJ
      ring
    exact hs'.hasFDerivAt.comp x
      (ContinuousLinearMap.proj i : Point d →L[ℝ] ℝ).hasFDerivAt
  have hsum : HasFDerivAt (fun y : Point d ↦ ∑ i, |y i| ^ r)
      (∑ i : Fin d, coordDeriv i) x :=
    HasFDerivAt.fun_sum (fun i _ ↦ hcoord i)
  change HasFDerivAt (fun y : Point d ↦ ∑ i, |y i| ^ r)
    (lpPowerFDeriv r x) x
  apply hsum.congr_fderiv
  ext h
  simp [coordDeriv, lpPowerFDeriv, pairingCLM, O3.powerDualityMap,
    O3.Experimental.scalarJ,
    ContinuousLinearMap.toSpanSingleton_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end V7.Stage5AboveTwoLower.S5ARepair
