-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_lpPower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:59:38.428426+00:00
-- url     : https://prove2.me/submissions/6baba93f-7661-48d1-8b3f-18108ef89cc6

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Theorems.hex_58.hex_a6.Thm_O3_Experimental_lpNorm_rpow_eq_lpPower
import Theorems.hex_77.hex_27.Thm_O3_Stage2RouteB_lpNorm_rpow_eq_lpPower


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    (x : Point d) : O3.lpPower p (Q x) = O3.lpPower p x := by
  rw [← O3.Stage2RouteB.lpNorm_rpow_eq_lpPower (by linarith : p ≠ 0),
    ← O3.Stage2RouteB.lpNorm_rpow_eq_lpPower (by linarith : p ≠ 0)]
  have hn := hsym.1 x
  change O3.lpNorm p (Q x) = O3.lpNorm p x at hn
  rw [hn]
end V7.Stage5AboveTwoLowerS5A2Envelope
