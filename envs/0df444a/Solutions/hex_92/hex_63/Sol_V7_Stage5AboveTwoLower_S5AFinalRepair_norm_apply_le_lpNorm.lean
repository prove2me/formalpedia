-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AFinalRepair.norm_apply_le_lpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:16:50.841255+00:00
-- url     : https://prove2.me/submissions/0a941637-5569-45a9-83b3-97f68bb689e7

import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Mathlib.Analysis.InnerProductSpace.NormPow
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Theorems.hex_61.hex_42.Thm_O3_Stage2RouteC_lpNorm_eq_piLpNorm
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open scoped BigOperators
open Asymptotics
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AFinalRepair
open S5ARepair
namespace V7.Stage5AboveTwoLower.S5AFinalRepair
theorem _root_.solution {s : ℝ} (hs : 1 ≤ s) {d : ℕ}
    (x : Point d) (i : Fin d) : |x i| ≤ O3.lpNorm s x := by
  let _ : Fact (1 ≤ ENNReal.ofReal s) :=
    ⟨ENNReal.one_le_ofReal.mpr hs⟩
  have h := PiLp.norm_apply_le
    (WithLp.toLp (ENNReal.ofReal s) x :
      PiLp (ENNReal.ofReal s) (fun _ : Fin d ↦ ℝ)) i
  rw [O3.Stage2RouteC.lpNorm_eq_piLpNorm hs x]
  simpa [Real.norm_eq_abs] using h
end V7.Stage5AboveTwoLower.S5AFinalRepair
