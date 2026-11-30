-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.kernelHessian_pairing_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:51:12.234121+00:00
-- url     : https://prove2.me/submissions/6470cd0e-7007-43a2-b1ba-0e9df401592f

import Definitions.hex_1a.hex_1c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ConditionalSmoothness
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Definitions.hex_c9.hex_80.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelHessianStructure
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_17.hex_38.Thm_O3_pairing_comm
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_94.hex_f5.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_hasFDerivAt_kernelFDeriv
import Theorems.hex_cf.hex_f8.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_hasFDerivAt_lowerKernelPhi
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
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r)
    {d : ℕ} (x e f : Point d) :
    O3.pairing e (kernelHessian r theta x f) =
      O3.pairing f (kernelHessian r theta x e) := by
  have hs := second_derivative_symmetric
    (f := lowerKernelPhi (d := d) r theta)
    (f' := kernelFDeriv (d := d) r theta)
    (f'' := kernelFDerivDerivative (d := d) r theta x)
    (fun y ↦ hasFDerivAt_lowerKernelPhi hr htheta htr y)
    (hasFDerivAt_kernelFDeriv hr htheta htr x) f e
  simpa [kernelFDerivDerivative, pairingCLMCLM_apply, pairingCLM_apply,
    O3.pairing_comm] using hs
end V7.Stage5AboveTwoLowerS5A2Envelope
