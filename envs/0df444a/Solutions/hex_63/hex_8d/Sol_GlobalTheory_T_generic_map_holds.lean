-- Prove2me | solution 1 for GlobalTheory.T.generic_map_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T15:27:50.651481+00:00
-- url     : https://prove2.me/submissions/473d4abc-afe9-403a-9e99-aa2da031a810

import Mathlib
import Definitions.hex_a8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericMapHolds
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_45.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericMapHoldsStatement
import Theorems.hex_0b.hex_da.Thm_GlobalTheory_GenMap_genMapSt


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
theorem _root_.solution : GenMapSt := by
  first | exact @GlobalTheory.GenMap.genMapSt | exact GlobalTheory.GenMap.genMapSt | (intros; apply GlobalTheory.GenMap.genMapSt <;> assumption)
end _root_.GlobalTheory.T
