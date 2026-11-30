-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.limitConj_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:19:14.933947+00:00
-- url     : https://prove2.me/submissions/6dcbc607-48e1-4062-a1e9-d3d7036503e5

import Mathlib
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.LocalField.Abstract
theorem _root_.solution (σ : G) (K : OpenSubgroup G) (g : (K : Subgroup G)) :
    limitConj σ K (g : TopologicalAbelianization (K : Subgroup G)) =
      (conjHom σ K g : TopologicalAbelianization ((conjOpen σ K : OpenSubgroup G) : Subgroup G)) :=
  rfl
end GroundTheory.LocalField.Abstract
