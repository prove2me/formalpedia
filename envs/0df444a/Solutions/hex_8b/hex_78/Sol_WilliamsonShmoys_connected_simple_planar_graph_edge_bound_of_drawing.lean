-- Prove2me | solution 1 for WilliamsonShmoys.connected_simple_planar_graph_edge_bound_of_drawing
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-27T01:29:08.10492+00:00
-- url     : https://prove2.me/submissions/fb6cc7cc-14fa-4b99-a19f-84c216991a60

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_73.hex_79.Thm_WilliamsonShmoys_planar_face_count_inequality_of_drawing

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hconn : L.Connected)
    (hdraw : HasPlanarDrawingOn L) :
    L.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  obtain ⟨f, hEuler, hFaceLength⟩ :=
    WilliamsonShmoys.planar_face_count_inequality_of_drawing
      L hV hconn hdraw
  omega