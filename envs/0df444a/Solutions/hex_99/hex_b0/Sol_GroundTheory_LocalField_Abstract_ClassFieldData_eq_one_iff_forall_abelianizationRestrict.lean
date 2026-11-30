-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.eq_one_iff_forall_abelianizationRestrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:15:27.090752+00:00
-- url     : https://prove2.me/submissions/61c52aa4-a12e-490c-a2c1-7f35e59e47ee

import Mathlib
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
import Theorems.hex_eb.hex_c1.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_mk_eq_one_iff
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
theorem _root_.solution (σ : TopologicalAbelianization (K : Subgroup G)) :
    σ = 1 ↔ ∀ (L : OpenSubgroup G) (hL : IsAbelianExtension K L)
      [((L : Subgroup G).subgroupOf K).Normal], abelianizationRestrict hL σ = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective σ
  rw [QuotientGroup.eq_one_iff, mem_topologicalClosure_commutator_iff]
  refine ⟨fun h L hL _ => ?_, fun h L hL => ?_⟩
  · rw [abelianizationRestrict_mk, mk_eq_one_iff]
    exact h L hL
  · have := hL.normal
    have h' := h L hL
    rwa [abelianizationRestrict_mk, mk_eq_one_iff] at h'
end GroundTheory.LocalField.Abstract.ClassFieldData
