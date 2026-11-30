-- Prove2me | solution 1 for Annulus.nearCount_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:33.289137+00:00
-- url     : https://prove2.me/submissions/83c4b787-0a2d-4fac-9a4f-b1ea15daf477

module
public import Mathlib
public import Definitions.hex_20.hex_f7.Def_PlanksLean_Overlap_OneDim

set_option autoImplicit true
@[expose] public section
public section
open Set
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {α : Type*} (T : Finset α) (u : α → ℝ) (x : ℝ) {s s' : ℝ} (h : s ≤ s') :
    nearCount T u x s ≤ nearCount T u x s' := by
  unfold nearCount
  exact Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.trans h⟩
end Annulus
