-- Prove2me | solution 1 for Annulus.count_eq_countF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:09.644846+00:00
-- url     : https://prove2.me/submissions/f06edc6b-a78b-423e-ad17-433a5419191e

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (F : Finset Plank) (x : Plane) :
    count F x = countF (fun P : F => P.1) x := by
  classical
  simp only [count, countF]
  rw [← Finset.card_map ⟨(Subtype.val : F → Plank), Subtype.val_injective⟩]
  congr 1
  ext P
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hP, hx⟩; exact ⟨⟨P, hP⟩, hx, rfl⟩
  · rintro ⟨⟨Q, hQ⟩, hx, rfl⟩; exact ⟨hQ, hx⟩
end Annulus
