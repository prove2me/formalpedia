-- Prove2me | solution 1 for NadelVanishingSeparation.NSI.pointSeparationPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T04:03:34.997258+00:00
-- url     : https://prove2.me/submissions/7c6cc756-fc06-46b5-bba3-8d42f6607de5

import Definitions.hex_53.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointSeparationPairOfPrincipalisation
import Definitions.hex_75.hex_95.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationClosed
import Definitions.hex_25.hex_15.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_NadelVanishing_TopPointSep
import Theorems.hex_df.hex_f2.Thm_GlobalTheory_pointSeparationPair_of_principalisation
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
theorem _root_.solution : GlobalTheory.Published.PointSeparationPair :=
  GlobalTheory.pointSeparationPair_of_principalisation PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisation_closed
end NadelVanishingSeparation.NSI
