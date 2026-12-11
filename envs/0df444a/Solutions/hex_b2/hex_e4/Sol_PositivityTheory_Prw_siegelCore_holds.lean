-- Prove2me | solution 1 for PositivityTheory.Prw.siegelCore_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-11T04:59:02.805033+00:00
-- url     : https://prove2.me/submissions/6274b546-475c-4534-8765-399a6f05a500

import Mathlib
import Definitions.hex_e5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SiegelSetUnitary
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Definitions.hex_b2.hex_71.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_PublishedTheoremStatements_SiegelSetUnitaryHolds
import Theorems.hex_2b.hex_5b.Thm_GlobalTheory_CompanionTheory_SiegelRed_siegelCore


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Prw
namespace PositivityTheory.Prw
theorem _root_.solution : PositivityTheory.ThKR.SiegelCore :=
  GlobalTheory.CompanionTheory.SiegelRed.siegelCore
end PositivityTheory.Prw
