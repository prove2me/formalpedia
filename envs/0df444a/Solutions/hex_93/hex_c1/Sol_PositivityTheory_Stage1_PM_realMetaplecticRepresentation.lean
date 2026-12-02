-- Prove2me | solution 1 for PositivityTheory.Stage1.PM.realMetaplecticRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:47:00.033141+00:00
-- url     : https://prove2.me/submissions/640b6e2a-a80e-4585-912a-1b881bb6c70c

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_Reductions_MetaplecticDerivatives_RealMetaplecticRepresentationHolds
import Definitions.hex_01.hex_a4.Def_Development_WeilBound_CoreStatements_StandardPublishedResults_StandardTheoremStatements_RealMetaplecticRepresentation
import Theorems.hex_24.hex_8d.Thm_PositivityTheory_ThKR_realMetaplecticRepresentation_holds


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
theorem _root_.solution : GlobalTheory.Published.RealMetaplecticRepresentation :=
  PositivityTheory.ThKR.realMetaplecticRepresentation_holds
end PositivityTheory.Stage1.PM
