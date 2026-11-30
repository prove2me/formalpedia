-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.ker_reciprocityLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:13.415173+00:00
-- url     : https://prove2.me/submissions/fedd6ffe-65cc-4f1f-90c0-af62a0a27432

import Mathlib
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
import Theorems.hex_f1.hex_43.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_abelianizationRestrict_reciprocityLimit
import Theorems.hex_99.hex_b0.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_eq_one_iff_forall_abelianizationRestrict
import Theorems.hex_74.hex_8d.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_injective
import Theorems.hex_45.hex_d3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_normal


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
theorem _root_.solution :
    (D.reciprocityLimit hax K).ker =
      ⨅ L : {L : OpenSubgroup G // IsAbelianExtension K L}, normGroup A K L.1 := by
  ext a
  rw [MonoidHom.mem_ker, eq_one_iff_forall_abelianizationRestrict, Subgroup.mem_iInf]
  refine ⟨fun h L => ?_, fun h L hL _ => ?_⟩
  · have := L.2.normal
    have h' := congrArg (D.reciprocity L.2.le hax) (h L.1 L.2)
    rw [D.reciprocity_abelianizationRestrict_reciprocityLimit hax L.2, map_one,
      QuotientGroup.eq_one_iff] at h'
    exact h'
  · apply D.reciprocity_injective hax hL
    rw [D.reciprocity_abelianizationRestrict_reciprocityLimit hax hL, map_one,
      QuotientGroup.eq_one_iff]
    exact h ⟨L, hL⟩
end GroundTheory.LocalField.Abstract.ClassFieldData
