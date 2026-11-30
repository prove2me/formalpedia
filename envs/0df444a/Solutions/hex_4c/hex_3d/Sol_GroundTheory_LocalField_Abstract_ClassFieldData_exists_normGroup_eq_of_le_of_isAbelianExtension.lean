-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.exists_normGroup_eq_of_le_of_isAbelianExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:08:48.687127+00:00
-- url     : https://prove2.me/submissions/6cb5bdf8-0812-4413-b442-1e2afad79b64

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Theorems.hex_45.hex_d3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_normal
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_69.hex_68.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_exists_reciprocity_mk_eq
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
theorem _root_.solution (hL : IsAbelianExtension K L)
    {B : Subgroup (fixedModule A (K : Subgroup G))} (hB : normGroup A K L ≤ B) :
    ∃ H : OpenSubgroup G, IsAbelianExtension K H ∧ L ≤ H ∧ normGroup A K H = B := by
  have := hL.normal
  set Q : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) :=
    (B.map (QuotientGroup.mk' (norm A (K : Subgroup G) (L : Subgroup G)).range)).comap
      (D.reciprocity hL.le hax) with hQ
  have hH : IsAbelianExtension K (fixedOpen hL.le Q) :=
    hL.mono (le_fixedOpen hL.le Q) (fixedOpen_le hL.le Q)
  have := hH.normal
  refine ⟨fixedOpen hL.le Q, hH, le_fixedOpen hL.le Q, ?_⟩
  ext a
  obtain ⟨x, hx⟩ := D.exists_reciprocity_mk_eq hax hL.le a
  rw [D.mem_normGroup_iff_of_reciprocity hax hH
    (D.reciprocity_mk_of_le hax hL.le hH.le (le_fixedOpen hL.le Q) x a hx), mem_fixedOpen]
  constructor
  · rintro ⟨_, hq⟩
    have hq' : D.reciprocity hL.le hax (x : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) ∈
        B.map (QuotientGroup.mk' (norm A (K : Subgroup G) (L : Subgroup G)).range) := hq
    rw [hx] at hq'
    obtain ⟨b, hbB, hba⟩ := Subgroup.mem_map.1 hq'
    obtain ⟨n, hn⟩ := QuotientGroup.eq.1 hba
    have ha : a = b * (b⁻¹ * a) := (mul_inv_cancel_left b a).symm
    rw [ha, ← hn]
    exact B.mul_mem hbB (hB ⟨n, rfl⟩)
  · intro ha
    refine ⟨x.2, ?_⟩
    show D.reciprocity hL.le hax (x : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) ∈
      B.map (QuotientGroup.mk' (norm A (K : Subgroup G) (L : Subgroup G)).range)
    rw [hx]
    exact ⟨a, ha, rfl⟩
end GroundTheory.LocalField.Abstract.ClassFieldData
