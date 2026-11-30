-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.isAbelianExtension_of_isMulCommutative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:43:35.315192+00:00
-- url     : https://prove2.me/submissions/e2ce7475-1726-4aba-8c83-5cc51a7c60e3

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
theorem _root_.solution (hLK : L ≤ K) [((L : Subgroup G).subgroupOf K).Normal]
    [IsMulCommutative ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K)] : IsAbelianExtension K L :=
  ⟨hLK, Subgroup.Normal.quotient_commutative_iff_commutator_le.1 inferInstance⟩
end GroundTheory.LocalField.Abstract
