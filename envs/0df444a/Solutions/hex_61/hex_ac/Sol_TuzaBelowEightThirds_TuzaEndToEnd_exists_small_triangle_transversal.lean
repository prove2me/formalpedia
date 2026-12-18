-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.exists_small_triangle_transversal
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:50:25.996545+00:00
-- url     : https://prove2.me/submissions/77b9f335-52b9-4f9c-93a9-15bf40367311

import Mathlib.Analysis.Real.Sqrt
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Theorems.hex_47.hex_c6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_upgraded_bootstrapped_cluster_bound

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open scoped Classical

theorem solution
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ C : Finset (Sym2 V), C ⊆ G.edgeFinset ∧
      (∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        s(u, v) ∈ C ∨ s(u, w) ∈ C ∨ s(v, w) ∈ C) ∧
      1149087 * C.card + 43527 * cDelta G ≤ 3062375 * nu G := by
  obtain ⟨C, hsub, hcov, hcard⟩ := exists_min_cover_subset G
  refine ⟨C, hsub, ?_, hcard.symm ▸ tuza_upgraded_bootstrapped_cluster_bound G⟩
  intro u v w huv huw hvw
  by_contra! h
  apply (isTriangleCover_iff_cliqueFree_deleteEdges.mp hcov) {u, v, w}
  apply SimpleGraph.is3Clique_triple_iff.mpr
  simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe]
  exact ⟨⟨huv, h.1⟩, ⟨huw, h.2.1⟩, ⟨hvw, h.2.2⟩⟩
