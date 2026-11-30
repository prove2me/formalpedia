-- Prove2me | solution 1 for WilliamsonShmoys.connected_drawing_face_incidence_bound
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-27T10:27:10.388999+00:00
-- url     : https://prove2.me/submissions/378fb560-3d67-4f82-8b35-15ecca03689f

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_70.hex_48.Thm_WilliamsonShmoys_connected_planar_drawing_simple_edge_bound

open WilliamsonShmoys

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hConn : G.Connected)
    (hCard : 3 <= Fintype.card V)
    (f : ℕ)
    (hEuler : Fintype.card V + f = G.edgeSet.ncard + 2) :
    3 * f <= 2 * G.edgeSet.ncard := by
  have hEdge :=
    WilliamsonShmoys.connected_planar_drawing_simple_edge_bound G hG hConn hCard
  omega