-- Prove2me | solution 1 for WilliamsonShmoys.connected_planar_simple_edge_bound_20261026
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-26T03:15:46.539716+00:00
-- url     : https://prove2.me/submissions/92850957-ed1d-4ccb-8246-4083b16a83ca

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_3d.hex_98.Thm_WilliamsonShmoys_connected_planar_drawing_triangulation_extension_20261026
import Theorems.hex_3f.hex_09.Thm_WilliamsonShmoys_edge_bound_of_spanning_triangulation_20261026

open WilliamsonShmoys

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hconn : K.Connected)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hV : 3 ≤ Fintype.card V) :
    K.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by
  obtain ⟨H, hplanarH, hsub, hcard⟩ :=
    WilliamsonShmoys.connected_planar_drawing_triangulation_extension_20261026
      K hconn hK hV
  exact WilliamsonShmoys.edge_bound_of_spanning_triangulation_20261026
    K hV H hsub hcard