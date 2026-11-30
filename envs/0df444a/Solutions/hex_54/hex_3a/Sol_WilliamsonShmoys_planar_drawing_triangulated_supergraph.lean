-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_triangulated_supergraph
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-27T05:25:24.580247+00:00
-- url     : https://prove2.me/submissions/44872233-48d9-4c93-a131-91986ae5c4b9

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_0e.hex_ea.Thm_WilliamsonShmoys_planar_drawing_supergraph_repair_543ac5d4
import Theorems.hex_b5.hex_b3.Thm_WilliamsonShmoys_maximal_planar_edge_count_repair_543ac5d4

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (S : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hS : WilliamsonShmoys.HasPlanarDrawingOn S) :
    ∃ T : SimpleGraph V,
      S <= T ∧ WilliamsonShmoys.HasPlanarDrawingOn T ∧
        3 * Fintype.card V = T.edgeSet.ncard + 6 := by
  obtain ⟨T, hST, hT, hmax⟩ :=
    WilliamsonShmoys.planar_drawing_supergraph_repair_543ac5d4 S hS
  exact ⟨T, hST, hT,
    WilliamsonShmoys.maximal_planar_edge_count_repair_543ac5d4 T hV hT hmax⟩