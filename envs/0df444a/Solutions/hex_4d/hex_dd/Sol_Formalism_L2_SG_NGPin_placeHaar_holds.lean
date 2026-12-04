-- Prove2me | solution 1 for Formalism.L2.SG.NGPin.placeHaar_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:59:00.884254+00:00
-- url     : https://prove2.me/submissions/2a71671f-7e1b-4269-8068-4f971ac644a7

import Mathlib
import Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_f5.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGPinLoc
import Theorems.hex_03.hex_a4.Thm_Formalism_L2_SG_NGPin_locRootHaar_holds
import Theorems.hex_d5.hex_b7.Thm_Formalism_L2_SG_RootPatterns_placeHaar_of_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGPin
namespace Formalism.L2.SG.NGPin
theorem _root_.solution : PlaceHaar := Formalism.L2.SG.RootPatterns.placeHaar_of_loc locRootHaar_holds
end Formalism.L2.SG.NGPin
