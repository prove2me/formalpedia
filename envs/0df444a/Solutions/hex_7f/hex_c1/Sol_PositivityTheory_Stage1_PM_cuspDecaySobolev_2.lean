-- Prove2me | solution 2 for PositivityTheory.Stage1.PM.cuspDecaySobolev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:23:54.175648+00:00
-- url     : https://prove2.me/submissions/c88114db-8266-48cb-a78c-763a9f679edc

import Definitions.hex_fe.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspidalModerateGrowthRapidDecay
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_56.hex_45.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsQuotHeightMulExpInfLe
import Definitions.hex_c3.hex_ea.Def_Development_WeilBound_CoreStatements_StandardPublishedResults_StandardTheoremStatements_CuspDecaySobolev
import Theorems.hex_61.hex_9b.Thm_GlobalTheory_CuspGeo_cuspDecayBound
import Theorems.hex_82.hex_30.Thm_GlobalTheory_Size_cuspDecaySobolev_of_bound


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
theorem _root_.solution : GlobalTheory.Published.CuspDecaySobolev :=
  GlobalTheory.Size.cuspDecaySobolev_of_bound GlobalTheory.CuspGeo.cuspDecayBound
end PositivityTheory.Stage1.PM
