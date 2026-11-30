-- Prove2me | solution 1 for finite_subgraph_edge_insertion_reachable__p2m_313288c9_76e4_493b_841a_755972300fa5_a3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:40:34.134127+00:00
-- url     : https://prove2.me/submissions/2732190a-6ea3-418e-ad56-a3f3535a43b8

import Definitions.hex_a4.hex_44.Def_EdgeInsertionReachable__p2m_313288c9_76e4_493b_841a_755972300fa5_a3
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic


theorem _root_.solution
    {V : Type} [Fintype V]
    (G H : SimpleGraph V) (hHG : H ≤ G) :
    EdgeInsertionReachable__p2m_313288c9_76e4_493b_841a_755972300fa5_a3 G H  := by
  classical
  have key : ∀ (S : Finset (Sym2 V)) (K : SimpleGraph V), K ≤ G → K.edgeFinset = S →
      EdgeInsertionReachable__p2m_313288c9_76e4_493b_841a_755972300fa5_a3 G K := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro K _ h
      have : K = ⊥ := SimpleGraph.edgeFinset_eq_empty.1 h
      rw [this]; exact .empty
    | insert e S he ih =>
      intro K hK h
      induction e using Sym2.ind with
      | h u v =>
        have huv : K.Adj u v := by
          have : s(u,v) ∈ K.edgeFinset := by rw [h]; exact Finset.mem_insert_self _ _
          simpa using this
        have hdel : (K.deleteEdges {s(u,v)}).edgeFinset = S := by
          ext x
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, ← SimpleGraph.mem_edgeFinset, h, Finset.mem_insert, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            exacts [absurd h1 h2, h1]
          · exact fun hx => ⟨Or.inr hx, fun e => he (e ▸ hx)⟩
        have hle : K.deleteEdges {s(u,v)} ≤ G := (SimpleGraph.deleteEdges_le _).trans hK
        have hr := ih _ hle (by convert hdel)
        have e2 : K.deleteEdges {s(u,v)} ⊔ SimpleGraph.edge u v = K := by
          ext a b
          simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.edge_adj]
          constructor
          · rintro (⟨h1, -⟩ | ⟨h1 | h1, -⟩)
            · exact h1
            · obtain ⟨rfl, rfl⟩ := h1; exact huv
            · obtain ⟨rfl, rfl⟩ := h1; exact huv.symm
          · intro hab
            by_cases hc : s(a,b) = s(u,v)
            · exact Or.inr ⟨Sym2.eq_iff.1 hc, hab.ne⟩
            · exact Or.inl ⟨hab, hc⟩
        have := EdgeInsertionReachable__p2m_313288c9_76e4_493b_841a_755972300fa5_a3.insert hr hle (hK huv) (by simp)
        rwa [e2] at this
  exact key _ H hHG rfl

