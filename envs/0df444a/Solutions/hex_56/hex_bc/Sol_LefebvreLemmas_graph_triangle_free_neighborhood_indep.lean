-- Prove2me | solution 1 for LefebvreLemmas.graph_triangle_free_neighborhood_indep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:52:42.280918+00:00
-- url     : https://prove2.me/submissions/887b6899-9207-465e-bcde-f3ca6541684f

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) (v : V) :
    G.IsIndepSet (G.neighborFinset v : Set V) ∧
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = G.maxDegree := by
  classical
  have hi (w : V) : G.IsIndepSet (G.neighborFinset w : Set V) := by
    rw [SimpleGraph.coe_neighborFinset]
    exact SimpleGraph.isIndepSet_neighborSet_of_triangleFree (G := G) hG w
  letI : Nonempty V := ⟨v⟩
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  exact ⟨hi v, G.neighborFinset w, hi w, hw.symm⟩
