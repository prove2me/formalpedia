-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.restYB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:47.820357+00:00
-- url     : https://prove2.me/submissions/138f624d-5fbb-4159-a56e-22c3a272b82a

import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_69.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RaisingKillOfInterface
import Definitions.hex_51.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPairOf
import Definitions.hex_04.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorFactorMemWeightSpace
import Definitions.hex_0f.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_YbatBase
import Definitions.hex_2e.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_YbatStep
import Definitions.hex_92.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNODrop
import Definitions.hex_3c.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains
import Theorems.hex_d0.hex_3f.Thm_Formalism_MainNotions_G_ExtremalProjector_restKill
import Theorems.hex_58.hex_62.Thm_Formalism_MainNotions_G_ExtremalProjector_restPair
import Theorems.hex_d1.hex_f5.Thm_Formalism_MainNotions_G_ExtremalProjector_restYB_of
import Theorems.hex_73.hex_92.Thm_Formalism_MainNotions_G_ExtremalProjector_ybat_base
import Theorems.hex_dc.hex_f4.Thm_Formalism_MainNotions_G_ExtremalProjector_ybat_symm
import Theorems.hex_61.hex_ef.Thm_P2M_Formalism_MainNotions_G_ExtremalProjector_restPair__of_2f4c0ac764f7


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : RestYB :=
  restYB_of (ybat_base D restKill restPair (restPair'_of restPair)) ybat_symm
end Formalism.MainNotions.G.ExtremalProjector
