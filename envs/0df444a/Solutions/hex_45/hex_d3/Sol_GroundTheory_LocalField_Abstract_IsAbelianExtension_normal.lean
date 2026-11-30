-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.IsAbelianExtension.normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:22:55.116136+00:00
-- url     : https://prove2.me/submissions/4ae15e8d-b480-4449-84a2-7a8fe61f8a7d

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups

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
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {K L : OpenSubgroup G}
namespace GroundTheory.LocalField.Abstract
namespace IsAbelianExtension
theorem _root_.solution (h : IsAbelianExtension K L) :
    ((L : Subgroup G).subgroupOf K).Normal :=
  Subgroup.Normal.of_commutator_le _ h.2
end IsAbelianExtension
end GroundTheory.LocalField.Abstract
