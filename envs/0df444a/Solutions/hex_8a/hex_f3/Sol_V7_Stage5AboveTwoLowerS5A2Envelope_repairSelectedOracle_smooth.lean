-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairSelectedOracle_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:32:11.898213+00:00
-- url     : https://prove2.me/submissions/ac4fae38-162e-42a0-b0e4-281b1ce22f8a

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Theorems.hex_8d.hex_50.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairSelectedGradient_lipschitz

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
    (hlip : IsOneLipschitz p ell) :
    IsLpSmooth p (repairMpd p d / chi) (repairSelectedOracle p d chi ell) := by
  exact fun x y ↦ repairSelectedGradient_lipschitz hp hd hchi ell hconv hlip x y
end V7.Stage5AboveTwoLowerS5A2Envelope
