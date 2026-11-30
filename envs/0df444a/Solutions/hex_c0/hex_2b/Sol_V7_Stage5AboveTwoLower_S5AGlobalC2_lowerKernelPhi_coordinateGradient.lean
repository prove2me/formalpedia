-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.lowerKernelPhi_coordinateGradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:48:15.447115+00:00
-- url     : https://prove2.me/submissions/e76d3060-b48f-468e-8883-cc5a4abbab52

import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Theorems.hex_cf.hex_f8.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_hasFDerivAt_lowerKernelPhi
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open scoped BigOperators
open Asymptotics
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    O3.IsCoordinateGradient (lowerKernelPhi (d := d) r theta)
      (kernelGradientVector r theta) := by
  intro x
  have hd := hasFDerivAt_lowerKernelPhi hr htheta htr x
  refine ⟨hd.differentiableAt, fun h ↦ ?_⟩
  rw [hd.fderiv]
  exact pairingCLM_apply _ _
end V7.Stage5AboveTwoLower.S5AGlobalC2
