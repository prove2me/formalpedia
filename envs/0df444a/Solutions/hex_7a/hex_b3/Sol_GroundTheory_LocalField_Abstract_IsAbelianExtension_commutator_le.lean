-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.IsAbelianExtension.commutator_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:39:47.718669+00:00
-- url     : https://prove2.me/submissions/76ae8c4e-6b8e-4745-b69f-d08756dfe453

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
    commutator (K : Subgroup G) ≤ (L : Subgroup G).subgroupOf K :=
  h.2
end IsAbelianExtension
end GroundTheory.LocalField.Abstract
