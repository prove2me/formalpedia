-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.girth_swap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:58:12.606899+00:00
-- url     : https://prove2.me/submissions/d0c2150f-6263-4de6-aa96-d0a8287b4b9e

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local
open AutomaticSelfReduction.Lifting
namespace GLUEgirth
theorem adj_iff {n Δ δ : ℕ} (G : Instance n Δ δ) (w : Fin G.nW) (b : Fin G.nB) :
    (∃ k : Fin Δ, (G.edge (w, k)).1 = b) ↔ (∃ j : Fin δ, (G.edge.symm (b, j)).1 = w) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(G.edge (w, k)).2, ?_⟩
    have : (b, (G.edge (w, k)).2) = G.edge (w, k) := Prod.ext hk.symm rfl
    rw [this, Equiv.symm_apply_apply]
  · rintro ⟨j, hj⟩
    refine ⟨(G.edge.symm (b, j)).2, ?_⟩
    have : (w, (G.edge.symm (b, j)).2) = G.edge.symm (b, j) := Prod.ext hj.symm rfl
    rw [this, Equiv.apply_symm_apply]
def iso {n Δ δ : ℕ} (G : Instance n Δ δ) : G.swap.graph ≃g G.graph where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    intro x y
    rcases x with b | w <;> rcases y with b' | w'
    · show G.graph.Adj (Sum.inr b) (Sum.inr b') ↔ G.swap.graph.Adj (Sum.inl b) (Sum.inl b')
      simp [Instance.graph]
    · show G.graph.Adj (Sum.inr b) (Sum.inl w') ↔ G.swap.graph.Adj (Sum.inl b) (Sum.inr w')
      simp only [Instance.graph, SimpleGraph.fromRel_adj, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and, false_or, or_false]
      exact (adj_iff G w' b).trans Iff.rfl
    · show G.graph.Adj (Sum.inl w) (Sum.inr b') ↔ G.swap.graph.Adj (Sum.inr w) (Sum.inl b')
      simp only [Instance.graph, SimpleGraph.fromRel_adj, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and, false_or, or_false]
      exact (adj_iff G w b').trans Iff.rfl
    · show G.graph.Adj (Sum.inl w) (Sum.inl w') ↔ G.swap.graph.Adj (Sum.inr w) (Sum.inr w')
      simp [Instance.graph]
end GLUEgirth
theorem solution {n Δ δ : ℕ} (G : Instance n Δ δ) (g : ℝ) (h : G.GirthAtLeast g) :
    G.swap.GirthAtLeast g := by
  intro v c hc
  have hc' : (c.map (GLUEgirth.iso G).toHom).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (GLUEgirth.iso G).injective).2 hc
  have := h _ _ hc'
  simpa using this
