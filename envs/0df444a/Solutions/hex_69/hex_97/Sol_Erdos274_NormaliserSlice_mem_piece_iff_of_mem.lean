-- Prove2me | solution 1 for Erdos274.NormaliserSlice.mem_piece_iff_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:26.953171+00:00
-- url     : https://prove2.me/submissions/a8e4eb01-2735-4518-a329-a6cb7f49453b

module
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Theorems.hex_34.hex_f8.Thm_Erdos274_NormaliserSlice_mem_piece

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
open scoped Pointwise
universe u v
open Erdos274.NormaliserSlice
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι) (N : Subgroup G)
namespace Erdos274.NormaliserSlice
theorem _root_.solution {i : ι} {δ : G ⧸ N} {x₀ x : G}
    (h₀ : x₀ ∈ piece C N i δ) :
    x ∈ piece C N i δ ↔ x₀⁻¹ * x ∈ C.parts i ⊓ N := by
  rw [mem_piece] at h₀ ⊢
  obtain ⟨hc₀, hδ₀⟩ := h₀
  rw [mem_leftCoset_iff] at hc₀
  rw [mem_leftCoset_iff, Subgroup.mem_inf]
  constructor
  · rintro ⟨hc, hδ⟩
    refine ⟨?_, ?_⟩
    · have := (C.parts i).mul_mem ((C.parts i).inv_mem hc₀) hc
      simpa [mul_assoc] using this
    · exact QuotientGroup.eq.mp (hδ₀.trans hδ.symm)
  · rintro ⟨hH, hN⟩
    refine ⟨?_, ?_⟩
    · have := (C.parts i).mul_mem hc₀ hH
      simpa [mul_assoc] using this
    · rw [← hδ₀]
      exact (QuotientGroup.eq.mpr hN).symm
end Erdos274.NormaliserSlice
