-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.galRestrict_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T09:52:42.451075+00:00
-- url     : https://prove2.me/submissions/711efbad-e71d-4043-b9ae-d447f1e8d482

import Mathlib
import Definitions.hex_79.hex_54.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoCyclic
import Definitions.hex_5b.hex_26.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_FunctorialityTransfer
import Definitions.hex_78.hex_7c.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoPGroup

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
open ProfiniteInteger
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
omit [IsTopologicalGroup G] [CompactSpace G]
namespace GroundTheory.LocalField.Abstract
theorem _root_.solution {K L M : OpenSubgroup G} [((L : Subgroup G).subgroupOf K).Normal]
    [((M : Subgroup G).subgroupOf K).Normal] (hLM : L ≤ M) :
    Function.Surjective (galRestrict (K := K) (L := M) (K' := K) (L' := L) le_rfl hLM) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H τ => exact ⟨(τ : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K), rfl⟩
end GroundTheory.LocalField.Abstract
