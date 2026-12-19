-- Prove2me | solution 1 for edge_reconstruction_density_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:26:32.975094+00:00
-- url     : https://prove2.me/submissions/1d3be35d-898f-4817-b426-19cbc809487d

import Mathlib

open SimpleGraph

theorem solution
    (h1 : ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
      (Fintype.card V).choose 2 < 2 * G.edgeSet.ncard →
      (∃ σ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
        Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((σ e : H.edgeSet) : Sym2 V)})) →
      Nonempty (G ≃g H))
    (h2 : ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
      Nat.factorial (Fintype.card V) < 2 ^ (G.edgeSet.ncard - 1) →
      (∃ σ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
        Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((σ e : H.edgeSet) : Sym2 V)})) →
      Nonempty (G ≃g H))
    (h3 : ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
      4 ≤ G.edgeSet.ncard →
      2 * G.edgeSet.ncard ≤ (Fintype.card V).choose 2 →
      2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card V) →
      (∃ σ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
        Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((σ e : H.edgeSet) : Sym2 V)})) →
      Nonempty (G ≃g H)) :
    ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
      4 ≤ G.edgeSet.ncard →
      (∃ σ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
        Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((σ e : H.edgeSet) : Sym2 V)})) →
      Nonempty (G ≃g H) := by
  intro V _ G H hE hEH
  by_cases hL : (Fintype.card V).choose 2 < 2 * G.edgeSet.ncard
  · exact h1 G H hL hEH
  · by_cases hM : Nat.factorial (Fintype.card V) < 2 ^ (G.edgeSet.ncard - 1)
    · exact h2 G H hM hEH
    · exact h3 G H hE (Nat.le_of_not_lt hL) (Nat.le_of_not_lt hM) hEH
