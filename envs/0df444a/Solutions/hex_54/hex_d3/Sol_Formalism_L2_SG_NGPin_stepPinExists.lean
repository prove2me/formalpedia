-- Prove2me | solution 1 for Formalism.L2.SG.NGPin.stepPinExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:45:36.518826+00:00
-- url     : https://prove2.me/submissions/1679f0aa-ef6b-4319-a90e-2492a0d5abb5

import Mathlib
import Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_f5.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGPinLoc
import Theorems.hex_4d.hex_dd.Thm_Formalism_L2_SG_NGPin_placeHaar_holds
import Theorems.hex_7a.hex_4b.Thm_Formalism_L2_SG_NGPin_stepPinExists_of_place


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
theorem _root_.solution : Formalism.L2.SG.NGAnalytic.StepPinExists := stepPinExists_of_place placeHaar_holds
end Formalism.L2.SG.NGPin
