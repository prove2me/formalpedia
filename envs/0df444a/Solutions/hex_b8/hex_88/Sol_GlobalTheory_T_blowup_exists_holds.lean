-- Prove2me | solution 1 for GlobalTheory.T.blowup_exists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:04:16.245584+00:00
-- url     : https://prove2.me/submissions/99906021-5ae2-47c1-b76e-bb317eedb5a1

import Mathlib
import Definitions.hex_c0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupExistsHolds
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_45.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupExistsHoldsStatement
import Theorems.hex_db.hex_46.Thm_GlobalTheory_TorRef_blowExSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TorRef GlobalTheory.ShFam
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : BlowExSt := by
  first | exact @GlobalTheory.TorRef.blowExSt | exact GlobalTheory.TorRef.blowExSt | (intros; apply GlobalTheory.TorRef.blowExSt <;> assumption)
end _root_.GlobalTheory.T
