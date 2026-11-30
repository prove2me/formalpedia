-- Prove2me | solution 1 for Erdos274.SevenJoin.card_mul_ncard_le_of_meet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:11.232397+00:00
-- url     : https://prove2.me/submissions/3216fb7c-5c81-4583-a2af-b1de70975375

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Theorems.hex_a8.hex_08.Thm_Erdos274_QuotientShadow_mem_shadow_iff
public import Theorems.hex_94.hex_34.Thm_Erdos274_Group_ExactCovering_exists_mem
public import Theorems.hex_c9.hex_ee.Thm_Erdos274_MassForm_mem_cell
public import Theorems.hex_d7.hex_1b.Thm_Erdos274_QuotientShadow_card_ptsOf
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
open scoped Pointwise
universe u v
open Erdos274.SevenJoin
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
variable (C : Group.ExactCovering G κ) (F : Subgroup G)
namespace Erdos274.SevenJoin
theorem _root_.solution (Ω : Set (G ⧸ F)) (T : Finset κ)
    (hT : ∀ j, ∀ δ ∈ Ω, δ ∈ QuotientShadow.shadow C F j → j ∈ T) :
    Nat.card F * Ω.ncard ≤ ∑ j ∈ T, Nat.card (C.parts j) := by
  classical
  rw [← QuotientShadow.card_ptsOf]
  have hsub : (QuotientGroup.mk ⁻¹' Ω : Set G) ⊆
      (QuotientShadow.ptsOf C T : Set G) := by
    intro z hz
    obtain ⟨k, hk⟩ := C.exists_mem z
    have hks : (z : G ⧸ F) ∈ QuotientShadow.shadow C F k := by
      rw [QuotientShadow.mem_shadow_iff]
      exact ⟨(C.reps k)⁻¹ * z, (mem_leftCoset_iff _).mp hk, by simp⟩
    rw [Finset.mem_coe]
    exact Finset.mem_biUnion.mpr ⟨k, hT k _ hz hks,
      (MassForm.mem_cell C).mpr hk⟩
  have h1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at h1
  have h2 := QuotientGroup.card_preimage_mk F Ω
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h2
  rw [← h2]
  exact h1
end Erdos274.SevenJoin
