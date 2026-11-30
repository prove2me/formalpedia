-- Prove2me | solution 1 for WilliamsonShmoys.simple_planar_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T20:34:09.846126+00:00
-- url     : https://prove2.me/submissions/be5097e0-54c2-4a0a-a089-9957b53d6815

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_60.hex_c8.Thm_WilliamsonShmoys_planar_drawing_face_count
import Theorems.hex_d1.hex_00.Thm_WilliamsonShmoys_face_count_edge_bound

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : HasPlanarDrawingOn K)
    (hconn : K.Connected)
    (hV : 3 ≤ Fintype.card V) :
    K.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  obtain ⟨f, heuler, hfaces⟩ :=
    WilliamsonShmoys.planar_drawing_face_count K hK hconn hV
  exact WilliamsonShmoys.face_count_edge_bound K hconn hV f heuler hfaces