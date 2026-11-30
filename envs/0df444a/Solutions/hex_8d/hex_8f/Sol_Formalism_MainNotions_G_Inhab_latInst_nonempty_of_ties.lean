-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.latInst_nonempty_of_ties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:13:59.809159+00:00
-- url     : https://prove2.me/submissions/93040855-0395-443d-8b56-cac86873e852

import Definitions.hex_6c.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLoc
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Theorems.hex_77.hex_68.Thm_Formalism_MainNotions_G_Inhab_gatHasPlaces_of_ties
import Theorems.hex_62.hex_8e.Thm_Formalism_MainNotions_G_Inhab_latInst_nonempty_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution {D : D7} (hT : GatTies D) : Nonempty (LatInst D) :=
  (latInst_nonempty_iff D).2 (gatHasPlaces_of_ties hT)
end Formalism.MainNotions.G.Inhab
