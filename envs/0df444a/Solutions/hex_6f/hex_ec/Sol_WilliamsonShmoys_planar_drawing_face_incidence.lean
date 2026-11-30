-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_face_incidence
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T22:40:16.932762+00:00
-- url     : https://prove2.me/submissions/8876d858-f822-4581-91f8-10cd3f9601bb

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_91.hex_18.Thm_WilliamsonShmoys_planar_drawing_edge_bound_for_face_incidence

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hconn : K.Connected)
    (hV : 3 ≤ Fintype.card V)
    (f : ℕ)
    (hEuler : K.edgeSet.ncard + 2 = Fintype.card V + f) :
    3 * f ≤ 2 * K.edgeSet.ncard := by
  have hEdge : K.edgeSet.ncard + 6 ≤ 3 * Fintype.card V :=
    WilliamsonShmoys.planar_drawing_edge_bound_for_face_incidence K hK hconn hV
  omega
