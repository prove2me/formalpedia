-- Prove2me | solution 1 for LefebvreLemmas.graph_diameter_two_of_half_min_degree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:08:24.762838+00:00
-- url     : https://prove2.me/submissions/8702b612-d0ba-401f-b211-cdaf7099806f

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : ∀ v, Fintype.card V ≤ 2 * G.degree v + 1) :
    G.Connected ∧ ∀ u v : V, u ≠ v → G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
  classical
  have hh (u v : V) (huv : u ≠ v) : G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
    by_cases hadj : G.Adj u v
    · exact Or.inl hadj
    apply Or.inr
    have hdeg : Fintype.card V - 1 ≤ G.degree u + G.degree v := by
      have hu := hδ u
      have hv := hδ v
      omega
    classical
    by_contra hno
    have hd : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      apply Finset.disjoint_left.mpr
      intro w hu hv
      exact hno ⟨w, (G.mem_neighborFinset _ _).mp hu, ((G.mem_neighborFinset _ _).mp hv).symm⟩
    have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ ({u, v} : Finset V)ᶜ := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · have ha := (G.mem_neighborFinset _ _).mp hw
        have hn : w ≠ v := fun he => hadj (he ▸ ha)
        simp [ha.ne.symm, hn]
      · have ha := (G.mem_neighborFinset _ _).mp hw
        have hn : w ≠ u := fun he => hadj (he ▸ ha.symm)
        simp [ha.ne.symm, hn]
    have hb := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, Finset.card_compl, Finset.card_pair huv] at hb
    have hp := Finset.card_le_univ ({u, v} : Finset V)
    rw [Finset.card_pair huv] at hp
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hb
    omega
  refine ⟨⟨?_⟩, hh⟩
  intro u v
  by_cases he : u = v
  · subst v
    exact SimpleGraph.Reachable.refl _
  rcases hh u v he with ha | ⟨w, huw, hwv⟩
  · exact ha.reachable
  · exact huw.reachable.trans hwv.reachable
