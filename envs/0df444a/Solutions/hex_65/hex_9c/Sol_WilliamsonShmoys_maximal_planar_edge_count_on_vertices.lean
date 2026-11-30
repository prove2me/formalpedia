-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_edge_count_on_vertices
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-27T03:43:40.799047+00:00
-- url     : https://prove2.me/submissions/4dad5fa4-ce74-4efd-a655-9428b10aeaa8

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Basic
import Theorems.hex_3e.hex_ad.Thm_WilliamsonShmoys_planar_edge_count_euler_upper_bound_v2
import Theorems.hex_f9.hex_9d.Thm_WilliamsonShmoys_maximal_planar_edge_count_triangulation_lower_bound_v2

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hmax : ∀ L : SimpleGraph V,
      K ≤ L → WilliamsonShmoys.HasPlanarDrawingOn L → L ≤ K) :
    3 * Fintype.card V = K.edgeSet.ncard + 6 := by
  have hup := WilliamsonShmoys.planar_edge_count_euler_upper_bound_v2 K hV hK
  have hlo := WilliamsonShmoys.maximal_planar_edge_count_triangulation_lower_bound_v2 K hV hK hmax
  omega