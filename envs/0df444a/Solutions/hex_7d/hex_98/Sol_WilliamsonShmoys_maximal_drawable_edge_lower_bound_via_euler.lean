-- Prove2me | solution 1 for WilliamsonShmoys.maximal_drawable_edge_lower_bound_via_euler
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-28T05:18:39.813745+00:00
-- url     : https://prove2.me/submissions/d1ae7a6d-d7a7-497c-bbf6-8b3ad613db23

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_de.hex_f6.Thm_WilliamsonShmoys_triangulated_euler_count_of_maximal

set_option autoImplicit false

open WilliamsonShmoys

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hCard : 3 <= Fintype.card V)
    (hMax : forall L : SimpleGraph V, K <= L ->
      WilliamsonShmoys.HasPlanarDrawingOn L -> L <= K) :
    3 * Fintype.card V <= K.edgeSet.ncard + 6 := by
  obtain ⟨f, hEuler, hTriangle⟩ :=
    WilliamsonShmoys.triangulated_euler_count_of_maximal K hK hCard hMax
  omega