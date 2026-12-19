-- Prove2me | solution 1 for NadelVanishingSeparation.NSI.nadelVanishingAndNonKltDivisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:49:01.692492+00:00
-- url     : https://prove2.me/submissions/6a2c94ec-3620-4e20-9ff6-26d8b84d0614

import Definitions.hex_7e.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopNadel
import Definitions.hex_a7.hex_1e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopIsolated
import Definitions.hex_25.hex_15.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopPointSep
import Definitions.hex_6d.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopNSI
import Theorems.hex_6a.hex_1f.Thm_NadelVanishingSeparation_NSI_isolatedNonKltDivisor
import Theorems.hex_bb.hex_75.Thm_NadelVanishingSeparation_NSI_nadelVanishingPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NadelVanishingSeparation NadelVanishingSeparation.NSI
namespace NadelVanishingSeparation.NSI
theorem _root_.solution : GlobalTheory.Published.NadelVanishingAndNonKltDivisor :=
  ⟨nadelVanishingPair, isolatedNonKltDivisor⟩
end NadelVanishingSeparation.NSI
