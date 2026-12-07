-- Prove2me | solution 1 for PositivityTheory.PfDR.deligneRibet_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:12:48.947272+00:00
-- url     : https://prove2.me/submissions/b658e396-36a2-44c4-aa63-c67f22a9e27d

import Definitions.hex_e2.hex_7b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeligneRibet_NotDvdAbsNorm
import Definitions.hex_4c.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeligneRibet_DeligneRibetHolds
import Theorems.hex_de.hex_a4.Thm_PositivityTheory_PfDRL_deligneRibet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.PfDR
theorem _root_.solution : GlobalTheory.Published.DeligneRibet :=
  PositivityTheory.PfDRL.deligneRibet
end PositivityTheory.PfDR
