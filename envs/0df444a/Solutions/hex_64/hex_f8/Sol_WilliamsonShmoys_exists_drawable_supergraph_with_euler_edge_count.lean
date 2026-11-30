-- Prove2me | solution 1 for WilliamsonShmoys.exists_drawable_supergraph_with_euler_edge_count
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T10:57:39.695508+00:00
-- url     : https://prove2.me/submissions/2f50f5d8-1fce-4747-b5f5-27b4af76111d

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_98.hex_62.Thm_WilliamsonShmoys_drawable_supergraph_has_maximal_extension
import Theorems.hex_bb.hex_e6.Thm_WilliamsonShmoys_maximal_drawable_graph_has_euler_edge_count

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : HasPlanarDrawingOn G)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ K : SimpleGraph V, G ≤ K ∧ HasPlanarDrawingOn K ∧
      K.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  obtain ⟨K, hGK, hK, hmax⟩ :=
    WilliamsonShmoys.drawable_supergraph_has_maximal_extension G hG
  exact ⟨K, hGK, hK,
    WilliamsonShmoys.maximal_drawable_graph_has_euler_edge_count K hK hcard hmax⟩