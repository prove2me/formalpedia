-- Prove2me | solution 1 for FactorialHypergraph.exists_proper_coloring
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:43.706473+00:00
-- url     : https://prove2.me/submissions/b9359f38-6da7-4f3a-9776-b2d7aefbf95c

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
namespace FactorialHypergraph
theorem _root_.solution (G : SimpleGraph α) [DecidableRel G.Adj] (D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ D) :
    ∃ c : α → Fin (D + 1), ∀ x y, G.Adj x y → c x ≠ c y := by
  suffices H : ∀ s : Finset α, ∃ c : α → Fin (D + 1),
      ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y by
    obtain ⟨c, hc⟩ := H Finset.univ
    exact ⟨c, fun x y hxy => hc x (Finset.mem_univ x) y (Finset.mem_univ y) hxy⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert v t hv ih =>
      obtain ⟨c, hc⟩ := ih
      -- the colours used by the already-coloured neighbours of `v`
      set N : Finset α := t.filter (fun y => G.Adj v y) with hN
      have hNcard : N.card ≤ D := by
        refine le_trans (Finset.card_le_card ?_) (hdeg v)
        intro y hy
        simp only [hN, Finset.mem_filter] at hy
        exact (SimpleGraph.mem_neighborFinset G v y).mpr hy.2
      have hlt : (N.image c).card < Fintype.card (Fin (D + 1)) := by
        have : (N.image c).card ≤ N.card := Finset.card_image_le
        simp only [Fintype.card_fin]
        omega
      obtain ⟨col, hcol⟩ : ∃ col : Fin (D + 1), col ∉ N.image c := by
        by_contra hcon
        push_neg at hcon
        have : (Finset.univ : Finset (Fin (D + 1))) ⊆ N.image c := fun x _ => hcon x
        have := Finset.card_le_card this
        simp only [Finset.card_univ] at this
        omega
      refine ⟨Function.update c v col, ?_⟩
      intro x hx y hy hxy
      have hne : x ≠ y := G.ne_of_adj hxy
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact absurd rfl hne
        · have hyv : y ≠ x := fun h => hv (h ▸ hy)
          rw [Function.update_self, Function.update_of_ne hyv]
          intro hcolc
          exact hcol (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, hcolc.symm⟩)
      · rcases hy with rfl | hy
        · have hxv : x ≠ y := fun h => hv (h ▸ hx)
          rw [Function.update_self, Function.update_of_ne hxv]
          intro hcolc
          refine hcol (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxy.symm⟩, hcolc⟩)
        · have hxv : x ≠ v := fun h => hv (h ▸ hx)
          have hyv : y ≠ v := fun h => hv (h ▸ hy)
          rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc x hx y hy hxy
end FactorialHypergraph
