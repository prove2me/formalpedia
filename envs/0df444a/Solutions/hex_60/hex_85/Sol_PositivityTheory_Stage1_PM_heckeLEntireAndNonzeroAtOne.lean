-- Prove2me | solution 1 for PositivityTheory.Stage1.PM.heckeLEntireAndNonzeroAtOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:49:12.38269+00:00
-- url     : https://prove2.me/submissions/6302ccb7-252b-4dd9-9cae-f2bfd3f0f5cb

import Definitions.hex_5a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqRepTopVecOfUnitriangular
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
import Definitions.hex_3c.hex_5b.Def_Development_WeilBound_CoreStatements_StandardPublishedResults_StandardTheoremStatements_HeckeLEntireAndNonzeroAtOne
import Theorems.hex_1a.hex_cf.Thm_GlobalTheory_Published_HeckeLEntireAndNonzeroAtOne_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Stage1 PositivityTheory.Stage1.PM
namespace PositivityTheory.Stage1.PM
theorem _root_.solution : GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne :=
  GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne_holds
end PositivityTheory.Stage1.PM
