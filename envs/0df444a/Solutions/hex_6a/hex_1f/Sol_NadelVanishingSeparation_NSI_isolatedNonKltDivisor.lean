-- Prove2me | solution 1 for NadelVanishingSeparation.NSI.isolatedNonKltDivisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:34:21.354856+00:00
-- url     : https://prove2.me/submissions/f79e81e5-cdbc-4709-b015-274510ad171a

import Definitions.hex_35.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolatedNonKltDivisorOfPrincipalisation
import Definitions.hex_75.hex_95.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationClosed
import Definitions.hex_a7.hex_1e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopIsolated
import Theorems.hex_53.hex_d7.Thm_GlobalTheory_isolatedNonKltDivisor_of_principalisation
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
theorem _root_.solution : GlobalTheory.Published.IsolatedNonKltDivisor :=
  GlobalTheory.isolatedNonKltDivisor_of_principalisation PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisation_closed
end NadelVanishingSeparation.NSI
