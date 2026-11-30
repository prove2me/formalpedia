-- Prove2me | solution 1 for FactorialHypergraph.indepSet_conflictGraph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:55:05.178792+00:00
-- url     : https://prove2.me/submissions/42409dcc-0271-4f62-a88d-38c4d1ca9b79

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
namespace FactorialHypergraph
theorem _root_.solution {ι : Type*} [DecidableEq ι] (col : ι → ℕ) (B : ι → Finset ℕ)
    (s : Finset ι) (hs : ∀ x ∈ s, ∀ y ∈ s, ¬ (conflictGraph col B).Adj x y) :
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → col x ≠ col y) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (B x) (B y)) := by
  constructor
  · intro x hx y hy hne hcol
    exact hs x hx y hy ⟨hne, Or.inl hcol⟩
  · intro x hx y hy hne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hcon
    exact hs x hx y hy ⟨hne, Or.inr (Finset.nonempty_of_ne_empty hcon)⟩
end FactorialHypergraph
