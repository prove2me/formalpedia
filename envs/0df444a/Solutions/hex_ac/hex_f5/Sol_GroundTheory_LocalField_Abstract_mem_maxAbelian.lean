-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.mem_maxAbelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:03:00.544178+00:00
-- url     : https://prove2.me/submissions/4766c444-d120-487a-9b67-4bef5d21bed0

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
variable [IsTopologicalGroup G]
namespace GroundTheory.LocalField.Abstract
theorem _root_.solution (hLK : L ≤ K) (x : (K : Subgroup G)) :
    (x : G) ∈ (maxAbelian hLK : Subgroup G) ↔
      x ∈ (L : Subgroup G).subgroupOf K ⊔ commutator (K : Subgroup G) :=
  Subgroup.mem_map_iff_mem Subtype.val_injective
end GroundTheory.LocalField.Abstract
