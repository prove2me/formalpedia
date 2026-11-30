-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.reciprocity_mk_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:49:15.642152+00:00
-- url     : https://prove2.me/submissions/c95cb4bc-95b3-48d8-abda-d8f6d0a40a05

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Theorems.hex_eb.hex_c1.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_mk_eq_one_iff
import Theorems.hex_74.hex_8d.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_injective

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
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A) (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
variable {K L : OpenSubgroup G}
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution (hL : IsAbelianExtension K L)
    [((L : Subgroup G).subgroupOf K).Normal] (x : (K : Subgroup G)) :
    D.reciprocity hL.le hax (x : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) = 1 ↔
      (x : G) ∈ (L : Subgroup G) := by
  rw [← mk_eq_one_iff, ← (D.reciprocity_injective hax hL).eq_iff, map_one]
end GroundTheory.LocalField.Abstract.ClassFieldData
