-- Prove2me | solution 1 for MSTCuts2027.Parallel.cycle_property
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:41:10.72943+00:00
-- url     : https://prove2.me/submissions/aee20b00-901e-444a-a908-c4a68836c846

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_01.hex_8d.Def_AppliedComb_GraphAlg_SpanningTree
import Theorems.hex_81.hex_47.Thm_AppliedComb_GraphAlg_exchange_principle

open FlowsNetworks.MultiTerminal

private theorem walk_cross {N : Type} {G : SimpleGraph N} (P : N → Prop) :
    ∀ {a b : N} (r : G.Walk a b), P a → ¬ P b → ∃ x y, G.Adj x y ∧ P x ∧ ¬ P y := by
  intro a b r
  induction r with
  | nil => intro h h'; exact absurd h h'
  | @cons a c b h _ ih =>
    intro ha hb
    by_cases hc : P c
    · exact ih hc hb
    · exact ⟨a, c, h, ha, hc⟩

theorem solution {N : Type} [Fintype N] [DecidableEq N]
    (H : SimpleGraph N) (hH : H.Connected) (a : Sym2 N → ℝ)
    {w : N} (O : H.Walk w w) (hO : O.IsCycle)
    (e : Sym2 N) (he : e ∈ O.edges) (hmin : ∀ e' ∈ O.edges, a e ≤ a e') :
    ∃ T : SimpleGraph N, IsMaximalSpanningSubtree H T a ∧ e ∉ T.edgeSet := by
  classical
  -- a maximal spanning subtree exists
  obtain ⟨T0, hT0le, hT0⟩ := hH.exists_isTree_le
  obtain ⟨T, hT, hTmax⟩ := Set.exists_max_image {T : SimpleGraph N | IsSpanningSubtree H T}
    (length a) (Set.toFinite _) ⟨T0, hT0le, hT0⟩
  have hTm : IsMaximalSpanningSubtree H T a := ⟨hT, fun T' h' => hTmax T' h'⟩
  by_cases heT : e ∉ T.edgeSet
  · exact ⟨T, hTm, heT⟩
  simp only [not_not] at heT
  induction e using Sym2.ind with
  | h x y =>
  have hTxy : T.Adj x y := heT
  -- the cycle graph
  set H' : SimpleGraph N := SimpleGraph.fromEdgeSet {g | g ∈ O.edges} with hH'
  have hOsub : ∀ g ∈ O.edges, g ∈ H'.edgeSet := by
    intro g hg
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨hg, H.not_isDiag_of_mem_edgeSet (O.edges_subset_edgeSet hg)⟩
  have hO' : (O.transfer H' hOsub).IsCycle := hO.transfer hOsub
  have hreach : (H'.deleteEdges {s(x, y)}).Reachable x y :=
    (SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.2
      ⟨w, O.transfer H' hOsub, hO', by simpa [SimpleGraph.Walk.edges_transfer] using he⟩).2
  obtain ⟨Q⟩ := hreach
  have hbr : ¬ (T.deleteEdges {s(x, y)}).Reachable x y :=
    SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.2.isAcyclic hTxy)
  obtain ⟨p, q, hadj, hp, hq⟩ := walk_cross (fun z => (T.deleteEdges {s(x, y)}).Reachable x z) Q
    (SimpleGraph.Reachable.refl x) hbr
  rw [SimpleGraph.deleteEdges_adj] at hadj
  obtain ⟨hadj', hne⟩ := hadj
  rw [SimpleGraph.fromEdgeSet_adj] at hadj'
  obtain ⟨hpqO, hpq⟩ := hadj'
  have hne' : s(p, q) ≠ s(x, y) := by simpa using hne
  have hHpq : H.Adj p q := O.edges_subset_edgeSet hpqO
  have hnT : ¬ T.Adj p q := by
    intro h
    apply hq
    exact hp.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨h, by simpa using hne'⟩))
  -- the tree path from p to q contains the edge xy
  let P : T.Path p q := (hT.2.connected.preconnected p q).some.toPath
  have hein : s(x, y) ∈ P.1.edges := by
    by_contra h
    apply hq
    refine hp.trans ⟨P.1.toDeleteEdges {s(x, y)} ?_⟩
    intro g hg hg'
    simp only [Set.mem_singleton_iff] at hg'
    subst hg'
    exact h hg
  obtain ⟨i, hi, hie⟩ := (SimpleGraph.Walk.mk_mem_edges_iff_exists P.1).1 hein
  have hex := (AppliedComb.GraphAlg.exchange_principle H T ⟨hT.1, hT.2⟩ p q hHpq hnT).2 P.1 P.2 i hi
  rw [hie] at hex
  set T' : SimpleGraph N := SimpleGraph.fromEdgeSet
    (insert s(p, q) {g ∈ T.edgeSet | g ≠ s(x, y)}) with hT'
  have hT'span : IsSpanningSubtree H T' := ⟨hex.1, hex.2⟩
  have hedge : ∀ g, g ∈ T'.edgeSet ↔ g = s(p, q) ∨ (g ∈ T.edgeSet ∧ g ≠ s(x, y)) := by
    intro g
    rw [hT', SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · rintro ⟨h1, _⟩
      simpa using h1
    · intro h
      refine ⟨by simpa using h, ?_⟩
      rcases h with rfl | ⟨h, _⟩
      · simpa using hpq
      · exact T.not_isDiag_of_mem_edgeSet h
  have hpqT : s(p, q) ∉ T.edgeSet := hnT
  have hlen : length a T' = length a T - a s(x, y) + a s(p, q) := by
    unfold length
    have hTe : s(x, y) ∈ Finset.univ.filter (fun g : Sym2 N => g ∈ T.edgeSet) := by simpa using heT
    have key : ∑ g ∈ insert s(p, q) ((Finset.univ.filter (fun g : Sym2 N => g ∈ T.edgeSet)).erase s(x, y)), a g
        = ∑ g ∈ Finset.univ.filter (fun g : Sym2 N => g ∈ T.edgeSet), a g - a s(x, y) + a s(p, q) := by
      rw [Finset.sum_insert (by simp [hpqT]), Finset.sum_erase_eq_sub hTe]
      ring
    convert key using 2
    · ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, hedge]
      tauto
  have hle : a s(x, y) ≤ a s(p, q) := hmin _ hpqO
  refine ⟨T', ⟨hT'span, fun T'' h'' => ?_⟩, ?_⟩
  · have := hTmax T'' h''
    linarith
  · intro hm
    rcases (hedge _).1 hm with h | ⟨_, h⟩
    · exact hne' h.symm
    · exact h rfl
