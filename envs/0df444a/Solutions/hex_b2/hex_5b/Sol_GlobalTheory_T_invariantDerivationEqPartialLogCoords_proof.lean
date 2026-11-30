-- Prove2me | solution 1 for GlobalTheory.T.invariantDerivationEqPartialLogCoords_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:46:52.668395+00:00
-- url     : https://prove2.me/submissions/f1ad000c-08fb-462b-8897-e3df59237cc2

import Mathlib
import Definitions.hex_ac.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationEqPartialLogCoordsProof
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_89.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationEqPartialLogCoordsProofStatement
import Theorems.hex_6d.hex_d4.Thm_GlobalTheory_InvDer_invDer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IsoTriv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : InvDerSt := by
  first | exact @GlobalTheory.InvDer.invDer | exact GlobalTheory.InvDer.invDer | (intros; apply GlobalTheory.InvDer.invDer <;> assumption)
end _root_.GlobalTheory.T
