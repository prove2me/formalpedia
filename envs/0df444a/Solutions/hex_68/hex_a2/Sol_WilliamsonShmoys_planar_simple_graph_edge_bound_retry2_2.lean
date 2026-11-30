-- Prove2me | solution 2 for WilliamsonShmoys.planar_simple_graph_edge_bound_retry2
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-27T22:50:19.976186+00:00
-- url     : https://prove2.me/submissions/4823a096-281f-4f8d-8233-30d0bb15619e

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_6c.hex_4b.Thm_WilliamsonShmoys_planar_drawing_connectedification_retry3
import Theorems.hex_19.hex_06.Thm_WilliamsonShmoys_connected_planar_edge_bound_retry3

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hCard : 3 ≤ Fintype.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  obtain ⟨H, hEdges, hConn, hHDraw⟩ :=
    WilliamsonShmoys.planar_drawing_connectedification_retry3 G hDraw hCard
  have hHBound :=
    WilliamsonShmoys.connected_planar_edge_bound_retry3 H hHDraw hConn hCard
  omega