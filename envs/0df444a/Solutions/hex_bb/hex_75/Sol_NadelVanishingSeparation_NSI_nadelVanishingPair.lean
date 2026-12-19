-- Prove2me | solution 1 for NadelVanishingSeparation.NSI.nadelVanishingPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T23:39:56.371153+00:00
-- url     : https://prove2.me/submissions/b68b4aea-f4b1-47b9-bfd2-30ffff098ad1

import Mathlib
import Definitions.hex_68.hex_6e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_NadelVanishingPairsOfPrincipalisation
import Definitions.hex_75.hex_95.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationClosed
import Definitions.hex_7e.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopNadel
import Theorems.hex_d5.hex_52.Thm_GlobalTheory_Discrepancy_nadelVanishingPair_of_principalisation
import Theorems.hex_dd.hex_c7.Thm_PositivityTheory_ResPlug_WeightsCompactStabilizer_principalisation_closed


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
theorem _root_.solution : GlobalTheory.Published.NadelVanishingPair :=
  GlobalTheory.Discrepancy.nadelVanishingPair_of_principalisation PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisation_closed
end NadelVanishingSeparation.NSI
