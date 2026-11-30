-- Prove2me | solution 1 for Erdos274.HallRestriction.coset_inter_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:05.77709+00:00
-- url     : https://prove2.me/submissions/5f96d4ad-2b84-4cee-aa76-56d3517b5441

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Theorems.hex_33.hex_61.Thm_Erdos274_HallRestriction_exists_mem_coset
public import Theorems.hex_43.hex_13.Thm_Erdos274_Group_ExactCovering_cellEquiv_apply
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.Group.ExactCovering.cellEquiv_apply
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
universe u v
open Erdos274
open Erdos274.HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]
variable [Finite G]
namespace Erdos274.HallRestriction
theorem _root_.solution {K X : Subgroup G} (h : X.relIndex K = X.index) (a b : G) :
    ((a • (X : Set G)) ∩ (b • (K : Set G))).Nonempty := by
  obtain ⟨y, hyK, hyX⟩ := exists_mem_coset h (b⁻¹ * a)
  refine ⟨b * y, ?_, ?_⟩
  · rw [mem_leftCoset_iff] at hyX ⊢
    have : (b⁻¹ * a)⁻¹ * y ∈ X := hyX
    simpa [mul_assoc] using this
  · rw [mem_leftCoset_iff]
    simpa using hyK
end Erdos274.HallRestriction
