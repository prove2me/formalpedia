-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.abelianizationRestrict_reciprocityLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:22:33.805619+00:00
-- url     : https://prove2.me/submissions/ae658136-09b5-4e8b-b4a8-31d2ad002e56

import Mathlib
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
import Theorems.hex_34.hex_2a.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbelianEquiv_apply
import Theorems.hex_f1.hex_43.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_abelianizationRestrict_reciprocityLimit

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
variable (K : OpenSubgroup G)
variable {K}
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution {L : OpenSubgroup G} (hL : IsAbelianExtension K L)
    [((L : Subgroup G).subgroupOf K).Normal] (a : fixedModule A (K : Subgroup G)) :
    abelianizationRestrict hL (D.reciprocityLimit hax K a) =
      (D.reciprocityAbelianEquiv hax hL).symm (a : tateZero A (K : Subgroup G) (L : Subgroup G)) := by
  rw [MulEquiv.eq_symm_apply, reciprocityAbelianEquiv_apply,
    D.reciprocity_abelianizationRestrict_reciprocityLimit hax hL]
end GroundTheory.LocalField.Abstract.ClassFieldData
