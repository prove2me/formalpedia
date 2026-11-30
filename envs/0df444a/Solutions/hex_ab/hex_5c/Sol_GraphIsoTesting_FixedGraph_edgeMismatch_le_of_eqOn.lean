-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.edgeMismatch_le_of_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:49:02.304593+00:00
-- url     : https://prove2.me/submissions/85351f85-c23f-4376-b330-036eb6bc684d

import Mathlib
import Definitions.hex_87.hex_66.Def_GraphIsoTesting_FixedGraph_GraphModel
namespace GraphIsoTesting.FixedGraph
theorem REP_edgeMismatch_eq {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (π : Equiv.Perm V) :
    edgeMismatch G H π = (((G.edgeFinset.image (Sym2.map π)) \ H.edgeFinset) ∪
      (H.edgeFinset \ (G.edgeFinset.image (Sym2.map π)))).card := by
  unfold edgeMismatch
  convert rfl
theorem REP_degreeBound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hG : DegreeBound G d) (v : V) : G.degree v ≤ d := by
  unfold DegreeBound at hG
  have := hG v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  convert this
theorem REP_symmDiff_card_le {α : Type} [DecidableEq α] (A B C : Finset α) :
    ((A \ C) ∪ (C \ A)).card ≤ ((B \ C) ∪ (C \ B)).card + (A \ B).card + (B \ A).card := by
  calc ((A \ C) ∪ (C \ A)).card ≤ (((B \ C) ∪ (C \ B)) ∪ (A \ B) ∪ (B \ A)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
        by_cases hB : x ∈ B <;> tauto
    _ ≤ (((B \ C) ∪ (C \ B)) ∪ (A \ B)).card + (B \ A).card := Finset.card_union_le _ _
    _ ≤ _ := by gcongr; exact Finset.card_union_le _ _
end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph

theorem solution {V : Type} [Fintype V] (G H : SimpleGraph V) (d : ℕ)
    (hG : DegreeBound G d) (π μ : Equiv.Perm V) (S : Finset V)
    (hS : ∀ v, v ∉ S → μ v = π v) :
    edgeMismatch G H μ ≤ edgeMismatch G H π + 2 * d * S.card := by
  classical
  rw [REP_edgeMismatch_eq, REP_edgeMismatch_eq]
  set ES := G.edgeFinset.filter (fun e => ∃ v ∈ S, v ∈ e) with hESdef
  have hES : ES.card ≤ d * S.card := by
    calc ES.card ≤ (S.biUnion fun v => G.incidenceFinset v).card := by
          apply Finset.card_le_card
          intro e he
          rw [hESdef, Finset.mem_filter] at he
          obtain ⟨v, hvS, hve⟩ := he.2
          rw [Finset.mem_biUnion]
          refine ⟨v, hvS, ?_⟩
          rw [SimpleGraph.mem_incidenceFinset]
          exact ⟨SimpleGraph.mem_edgeFinset.mp he.1, hve⟩
      _ ≤ ∑ v ∈ S, (G.incidenceFinset v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, d := by
          apply Finset.sum_le_sum
          intro v _
          rw [SimpleGraph.card_incidenceFinset_eq_degree]
          exact REP_degreeBound G d hG v
      _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsame : ∀ e ∈ G.edgeFinset, e ∉ ES → Sym2.map μ e = Sym2.map π e := by
    intro e he hne
    have hno : ∀ v ∈ e, v ∉ S := by
      intro v hv hvS
      exact hne (by rw [hESdef, Finset.mem_filter]; exact ⟨he, v, hvS, hv⟩)
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk]
      rw [hS a (hno a (Sym2.mem_mk_left a b)), hS b (hno b (Sym2.mem_mk_right a b))]
  have k1 : (G.edgeFinset.image (Sym2.map μ)) \ (G.edgeFinset.image (Sym2.map π)) ⊆
      ES.image (Sym2.map μ) := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_image] at hx
    obtain ⟨⟨e, he, rfl⟩, hn⟩ := hx
    rw [Finset.mem_image]
    refine ⟨e, ?_, rfl⟩
    by_contra hne
    exact hn ⟨e, he, (hsame e he hne).symm⟩
  have k2 : (G.edgeFinset.image (Sym2.map π)) \ (G.edgeFinset.image (Sym2.map μ)) ⊆
      ES.image (Sym2.map π) := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_image] at hx
    obtain ⟨⟨e, he, rfl⟩, hn⟩ := hx
    rw [Finset.mem_image]
    refine ⟨e, ?_, rfl⟩
    by_contra hne
    exact hn ⟨e, he, hsame e he hne⟩
  have c1 := (Finset.card_le_card k1).trans Finset.card_image_le
  have c2 := (Finset.card_le_card k2).trans Finset.card_image_le
  have := REP_symmDiff_card_le (G.edgeFinset.image (Sym2.map μ)) (G.edgeFinset.image (Sym2.map π))
    H.edgeFinset
  nlinarith
