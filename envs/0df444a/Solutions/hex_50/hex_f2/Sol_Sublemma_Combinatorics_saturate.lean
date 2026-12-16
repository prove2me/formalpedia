-- Prove2me | solution 1 for Sublemma.Combinatorics.saturate
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T18:44:56.991683+00:00
-- url     : https://prove2.me/submissions/ea35bdf7-ffbc-4533-b0fd-fcc2811e0019

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic

open SimpleGraph

theorem solution {V : Type*} [Finite V] (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ v, (G.neighborSet v).ncard ≤ d) :
    ∃ F : SimpleGraph V, G ≤ F ∧ (∀ v, (F.neighborSet v).ncard ≤ d) ∧
      ∀ u v, u ≠ v → (F.neighborSet u).ncard < d → (F.neighborSet v).ncard < d →
        F.Adj u v := by
  let S : Set (SimpleGraph V) := {F | G ≤ F ∧ ∀ v, (F.neighborSet v).ncard ≤ d}
  obtain ⟨F, ⟨hGF, hF⟩, hmax⟩ := (Set.toFinite S).exists_maximal ⟨G, le_rfl, hd⟩
  refine ⟨F, hGF, hF, ?_⟩
  intro u v huv hu hv
  by_contra h
  have hlt := F.lt_sup_edge u v huv h
  apply hlt.not_ge
  refine hmax ⟨hGF.trans hlt.le, ?_⟩ hlt.le
  intro w
  by_cases hw : w = u
  · subst w
    refine (Set.ncard_le_ncard (t := insert v (F.neighborSet u)) ?_).trans
      ((Set.ncard_insert_le _ _).trans hu)
    intro x hx
    simp only [mem_neighborSet, sup_adj, edge_adj, huv] at hx
    simp only [Set.mem_insert_iff, mem_neighborSet]
    tauto
  by_cases hw2 : w = v
  · subst w
    refine (Set.ncard_le_ncard (t := insert u (F.neighborSet v)) ?_).trans
      ((Set.ncard_insert_le _ _).trans hv)
    intro x hx
    simp only [mem_neighborSet, sup_adj, edge_adj, huv.symm] at hx
    simp only [Set.mem_insert_iff, mem_neighborSet]
    tauto
  · refine (Set.ncard_le_ncard ?_).trans (hF w)
    intro x hx
    simpa [sup_adj, edge_adj, hw, hw2] using hx
