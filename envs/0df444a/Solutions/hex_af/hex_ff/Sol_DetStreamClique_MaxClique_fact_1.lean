-- Prove2me | solution 1 for DetStreamClique.MaxClique.fact_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:17:59.739214+00:00
-- url     : https://prove2.me/submissions/2858847e-351c-498f-b03f-3e176ee1cddb

import Mathlib
import Definitions.hex_05.hex_0b.Def_DetStreamClique_MaxClique_Graphs

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.Aux_F1

noncomputable def edgeList {n : ℕ} (G : Graph n) : GraphStream n :=
  (Set.toFinite G.edgeSet).toFinset.toList

lemma mem_edgeList {n : ℕ} (G : Graph n) (e : Edge n) :
    e ∈ edgeList G ↔ e ∈ G.edgeSet := by
  simp [edgeList]

lemma nodup_edgeList {n : ℕ} (G : Graph n) : (edgeList G).Nodup :=
  Finset.nodup_toList _

lemma valid_append {n : ℕ} (A B : Graph n) (h : EdgeDisjoint A B) :
    ValidStream (edgeList A ++ edgeList B) := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨nodup_edgeList A, nodup_edgeList B, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [mem_edgeList] at ha hb
    exact Set.disjoint_left.mp h ha hb
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rw [mem_edgeList] at he
      exact SimpleGraph.not_isDiag_of_mem_edgeSet _ he
    · rw [mem_edgeList] at he
      exact SimpleGraph.not_isDiag_of_mem_edgeSet _ he

lemma streamGraph_append {n : ℕ} (A B : Graph n) :
    streamGraph (edgeList A ++ edgeList B) = A ⊔ B := by
  ext u v
  simp only [streamGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, List.mem_append,
    mem_edgeList, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h
    refine ⟨h, ?_⟩
    rcases h with h | h
    · exact h.ne
    · exact h.ne

end DetStreamClique.MaxClique.Aux_F1

open DetStreamClique.MaxClique DetStreamClique.MaxClique.Aux_F1 in
theorem solution {n : ℕ} {S : Type} [Fintype S]
    (a : StreamingMachine (Edge n) (Finset (Fin n)) S)
    (β : ℝ) (hβ : 1 ≤ β) (s : ℕ) (hbits : FitsBits S s)
    (hcorrect : StreamCorrect a β) :
    ∃ π : OneWayProtocol (Graph n) (Graph n) S (Finset (Fin n)),
      ProtocolCorrect π β ∧ FitsBits S s := by
  refine ⟨⟨fun A => (edgeList A).foldl (fun st e => a.update e st) a.init,
    fun st B => a.output ((edgeList B).foldl (fun st e => a.update e st) st)⟩, ?_, hbits⟩
  intro A B hAB
  have h := hcorrect _ (valid_append A B hAB)
  rw [streamGraph_append] at h
  simpa [StreamingMachine.run, List.foldl_append] using h
