-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.raising_operators_kill_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:32:26.763239+00:00
-- url     : https://prove2.me/submissions/bdcde657-95f5-4d4d-915b-30ff68814f3a

import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_69.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RaisingKillOfInterface
import Definitions.hex_51.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPairOf
import Definitions.hex_04.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorFactorMemWeightSpace
import Definitions.hex_0f.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_YbatBase
import Definitions.hex_2e.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_YbatStep
import Definitions.hex_92.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNODrop
import Definitions.hex_3c.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains
import Theorems.hex_64.hex_52.Thm_Formalism_MainNotions_G_ExtremalProjector_restYB
import Theorems.hex_8e.hex_1a.Thm_Formalism_MainNotions_G_ExtremalProjector_raising_kill_of_interface
import Theorems.hex_01.hex_d9.Thm_Formalism_MainNotions_G_ExtremalProjector_restComm
import Theorems.hex_91.hex_ca.Thm_Formalism_MainNotions_G_ExtremalProjector_restConn
import Theorems.hex_d0.hex_3f.Thm_Formalism_MainNotions_G_ExtremalProjector_restKill


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution (D : Formalism.BasicNotions.D7) : SimpleRaisingKillsExtremalProjector :=
  raising_kill_of_interface restConn restComm (restYB D) restKill
end Formalism.MainNotions.G.ExtremalProjector
