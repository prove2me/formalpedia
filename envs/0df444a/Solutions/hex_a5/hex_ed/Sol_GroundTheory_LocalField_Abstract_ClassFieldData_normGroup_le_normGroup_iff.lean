-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.normGroup_le_normGroup_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:08:26.756299+00:00
-- url     : https://prove2.me/submissions/6565dfaa-407e-441b-bd0a-144b7408e58d

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Theorems.hex_45.hex_d3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_normal
import Theorems.hex_35.hex_89.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_inf
import Theorems.hex_71.hex_8c.Thm_GroundTheory_LocalField_Abstract_normGroup_mono
import Theorems.hex_dc.hex_47.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_mk_of_le
import Theorems.hex_05.hex_92.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_mem_normGroup_iff_of_reciprocity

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
variable {K L L' : OpenSubgroup G}
include D hax
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution (hL : IsAbelianExtension K L) (hL' : IsAbelianExtension K L') :
    normGroup A K L ≤ normGroup A K L' ↔ L ≤ L' := by
  refine ⟨fun h => ?_, fun h => normGroup_mono h hL'.le⟩
  have hI := hL.inf hL'
  have := hI.normal
  have := hL.normal
  have := hL'.normal
  intro g hg
  have hgK : g ∈ (K : Subgroup G) := hL.le hg
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (D.reciprocity hI.le hax
    ((⟨g, hgK⟩ : (K : Subgroup G)) : (K : Subgroup G) ⧸ ((L ⊓ L' : OpenSubgroup G) : Subgroup G).subgroupOf K))
  have h1 := D.reciprocity_mk_of_le hax hI.le hL.le inf_le_left ⟨g, hgK⟩ a ha.symm
  have h2 := D.reciprocity_mk_of_le hax hI.le hL'.le inf_le_right ⟨g, hgK⟩ a ha.symm
  exact (D.mem_normGroup_iff_of_reciprocity hax hL' h2).1
    (h ((D.mem_normGroup_iff_of_reciprocity hax hL h1).2 hg))
end GroundTheory.LocalField.Abstract.ClassFieldData
