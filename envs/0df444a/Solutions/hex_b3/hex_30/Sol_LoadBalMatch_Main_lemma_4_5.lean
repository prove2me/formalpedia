-- Prove2me | solution 1 for LoadBalMatch.Main.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:33:15.123613+00:00
-- url     : https://prove2.me/submissions/bd061503-ebfb-4e92-95c5-c01a7d981c0b

import Mathlib
import Definitions.hex_7a.hex_93.Def_LoadBalMatch_Main_Matching
import Definitions.hex_43.hex_47.Def_LoadBalMatch_Main_Stable

namespace LoadBalMatch.Main

namespace L45

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem le_mu (H : SimpleGraph V) (M : Finset (Sym2 V)) (hM : IsMatchingIn H M) :
    M.card ≤ matchingNumber H := by
  classical
  unfold matchingNumber
  convert Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ M, hM⟩)

theorem exists_max (H : SimpleGraph V) : ∃ M, IsMatchingIn H M ∧ M.card = matchingNumber H := by
  classical
  have hne : ((Finset.univ : Finset (Finset (Sym2 V))).filter (IsMatchingIn H)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [IsMatchingIn]⟩⟩
  obtain ⟨M, hM, he⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  refine ⟨M, (Finset.mem_filter.1 hM).2, ?_⟩
  unfold matchingNumber
  convert he.symm

theorem mu_mono {H H' : SimpleGraph V} (h : H ≤ H') : matchingNumber H ≤ matchingNumber H' := by
  obtain ⟨M, hM, hc⟩ := exists_max H
  rw [← hc]
  exact le_mu H' M ⟨fun e he => SimpleGraph.edgeSet_mono h (hM.1 e he), hM.2⟩

theorem le_add (H : SimpleGraph V) (F : Set (Sym2 V)) : H ≤ addEdges H F := le_sup_left

/-- Adding one edge raises the matching number by at most one. -/
theorem add_one (K : SimpleGraph V) (f : Sym2 V) :
    matchingNumber (addEdges K {f}) ≤ matchingNumber K + 1 := by
  obtain ⟨M, hM, hc⟩ := exists_max (addEdges K {f})
  rw [← hc]
  have hM' : IsMatchingIn K (M.erase f) := by
    refine ⟨fun e he => ?_, fun e he g hg hne v hv => hM.2 e (Finset.mem_of_mem_erase he) g
      (Finset.mem_of_mem_erase hg) hne v hv⟩
    have he' := hM.1 e (Finset.mem_of_mem_erase he)
    unfold addEdges at he'
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet] at he'
    rcases he' with h | h
    · exact h
    · exact absurd (Set.mem_singleton_iff.1 h.1) (Finset.ne_of_mem_erase he)
  have := le_mu K _ hM'
  have h2 := Finset.pred_card_le_card_erase (s := M) (a := f)
  omega

theorem add_comm' (H : SimpleGraph V) (e f : Sym2 V) :
    addEdges (addEdges H {f}) {e} = addEdges (addEdges H {e}) {f} := by
  unfold addEdges
  rw [sup_assoc, sup_assoc, sup_comm (SimpleGraph.fromEdgeSet {f})]

theorem add_twice (H : SimpleGraph V) (f : Sym2 V) :
    addEdges (addEdges H {f}) {f} = addEdges H {f} := by
  unfold addEdges
  rw [sup_assoc, sup_idem]

noncomputable def step (H : SimpleGraph V) (e : Sym2 V) : SimpleGraph V :=
  if matchingNumber H < matchingNumber (addEdges H {e}) then addEdges H {e} else H

theorem fold_inv (G : SimpleGraph V) :
    ∀ (rest done : List (Sym2 V)) (H : SimpleGraph V), H ≤ G →
      (∀ e ∈ rest, e ∈ G.edgeSet) →
      (∀ e ∈ done, matchingNumber (addEdges H {e}) ≤ matchingNumber H) →
      rest.foldl step H ≤ G ∧
        ∀ e ∈ done ++ rest, matchingNumber (addEdges (rest.foldl step H) {e}) ≤
          matchingNumber (rest.foldl step H)
  | [], done, H, hHG, _, hinv => by simpa using ⟨hHG, hinv⟩
  | f :: rest, done, H, hHG, hrest, hinv => by
    rw [List.foldl_cons]
    have hf : f ∈ G.edgeSet := hrest f List.mem_cons_self
    have key : step H f ≤ G ∧
        ∀ e ∈ done ++ [f], matchingNumber (addEdges (step H f) {e}) ≤
          matchingNumber (step H f) := by
      unfold step
      split_ifs with hlt
      · refine ⟨sup_le hHG ?_, ?_⟩
        · rw [SimpleGraph.fromEdgeSet_le]
          intro x hx
          rw [Set.mem_singleton_iff.1 hx.1]
          exact hf
        · intro e he
          rcases List.mem_append.1 he with he | he
          · rw [add_comm']
            have := add_one (addEdges H {e}) f
            have := hinv e he
            omega
          · rw [List.mem_singleton.1 he, add_twice]
      · refine ⟨hHG, ?_⟩
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact hinv e he
        · rw [List.mem_singleton.1 he]; omega
    have := fold_inv G rest (done ++ [f]) (step H f) key.1
      (fun e he => hrest e (List.mem_cons_of_mem _ he)) key.2
    simpa using this

theorem main (G H₀ : SimpleGraph V) (σ : List (Sym2 V)) (hH₀ : H₀ ≤ G)
    (hσ : IsEdgeStream G σ) : IsStable G (stabilize H₀ σ) := by
  have hs : stabilize H₀ σ = σ.foldl step H₀ := rfl
  obtain ⟨hle, hinv⟩ := fold_inv G σ [] H₀ hH₀ (fun e he => (hσ.2 e).1 he) (by simp)
  rw [hs]
  refine ⟨hle, fun e he => le_antisymm ?_ (mu_mono (le_add _ _))⟩
  exact hinv e (by simpa using (hσ.2 e).2 he)

end L45

end LoadBalMatch.Main

open LoadBalMatch.Main in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G H₀ : SimpleGraph V)
    (σ : List (Sym2 V)) (hH₀ : H₀ ≤ G) (hσ : IsEdgeStream G σ) :
    IsStable G (stabilize H₀ σ) :=
  L45.main G H₀ σ hH₀ hσ

#print axioms solution
