-- Prove2me | solution 1 for Erdos274.QuotientShadow.mem_shadow_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:59.714033+00:00
-- url     : https://prove2.me/submissions/b99acbc9-5aeb-418c-8c4a-41ab119e88d8

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Theorems.hex_34.hex_f8.Thm_Erdos274_NormaliserSlice_mem_piece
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
open Erdos274.QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open NormaliserSlice MassForm
variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)
namespace Erdos274.QuotientShadow
theorem _root_.solution {j : ι} {δ : G ⧸ F} :
    δ ∈ shadow C F j ↔ ∃ h ∈ C.parts j, ((C.reps j * h : G) : G ⧸ F) = δ := by
  change (piece C F j δ).Nonempty ↔ _
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hc, hδ⟩ := (mem_piece C F).mp hx
    rw [mem_leftCoset_iff] at hc
    exact ⟨_, hc, by simpa using hδ⟩
  · rintro ⟨h, hh, hδ⟩
    refine ⟨C.reps j * h, (mem_piece C F).mpr ⟨?_, hδ⟩⟩
    rw [mem_leftCoset_iff]
    simpa using hh
end Erdos274.QuotientShadow
