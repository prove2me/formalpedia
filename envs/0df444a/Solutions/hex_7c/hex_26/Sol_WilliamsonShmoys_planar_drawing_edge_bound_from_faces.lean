-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_edge_bound_from_faces
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T00:56:01.367794+00:00
-- url     : https://prove2.me/submissions/47b20269-41c3-41ed-a861-5ef9fddb407d

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Theorems.hex_78.hex_29.Thm_WilliamsonShmoys_planar_drawing_face_counts_with_correct_incidence

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hconn : H.Connected)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H) :
    H.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  obtain ⟨f, hEuler, hIncidence⟩ :=
    WilliamsonShmoys.planar_drawing_face_counts_with_correct_incidence
      H hV hconn hH
  omega