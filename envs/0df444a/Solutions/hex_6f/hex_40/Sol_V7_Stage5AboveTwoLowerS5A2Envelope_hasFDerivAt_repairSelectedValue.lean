-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.hasFDerivAt_repairSelectedValue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:00:58.856713+00:00
-- url     : https://prove2.me/submissions/8f53b905-e87c-451c-bdc5-428264b95fab

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Theorems.hex_15.hex_62.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairMpd_nonneg
import Theorems.hex_21.hex_d2.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairSelectedGradient_support
import Theorems.hex_8d.hex_50.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairSelectedGradient_lipschitz
import Theorems.hex_b7.hex_31.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_hasFDerivAt_of_global_support_and_lp_lipschitz


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hlip : IsOneLipschitz p ell) (x : Point d) :
    HasFDerivAt (repairSelectedOracle p d chi ell).value
      (pairingCLM ((repairSelectedOracle p d chi ell).gradient x)) x := by
  apply hasFDerivAt_of_global_support_and_lp_lipschitz
    (by linarith : 1 < p) (div_nonneg (repairMpd_nonneg hp hd) hchi.le)
  · exact fun a b ↦ repairSelectedGradient_support hp hd hchi ell hconv hlip a b
  · exact fun a b ↦ repairSelectedGradient_lipschitz hp hd hchi ell hconv hlip a b
end V7.Stage5AboveTwoLowerS5A2Envelope
