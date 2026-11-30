-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_11_pivot_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:05:18.191775+00:00
-- url     : https://prove2.me/submissions/d21ad77d-e18f-4c23-ab20-2b84b6ceb5f1

import Mathlib

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W R : Finset V) (hW : ∀ u v, G.Adj u v → u ∈ W ∨ v ∈ W) :
    ∑ v ∈ R, (R.filter (fun u => G.Adj v u ∧ u ∉ W)).card ≤
      ∑ v ∈ R, (R.filter (fun u => G.Adj v u ∧ u ∈ W)).card := by
  -- both sides count ordered pairs; swap injects the left set into the right set
  have hL : ∑ v ∈ R, (R.filter (fun u => G.Adj v u ∧ u ∉ W)).card =
      ((R ×ˢ R).filter (fun p => G.Adj p.1 p.2 ∧ p.2 ∉ W)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
  have hR : ∑ v ∈ R, (R.filter (fun u => G.Adj v u ∧ u ∈ W)).card =
      ((R ×ˢ R).filter (fun p => G.Adj p.1 p.2 ∧ p.2 ∈ W)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
  rw [hL, hR]
  refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp ⊢
    obtain ⟨⟨h1, h2⟩, hadj, hnot⟩ := hp
    refine ⟨⟨h2, h1⟩, hadj.symm, ?_⟩
    rcases hW _ _ hadj with h | h
    · exact h
    · exact absurd h hnot
  · intro p _ q _ h
    exact Prod.swap_injective h
