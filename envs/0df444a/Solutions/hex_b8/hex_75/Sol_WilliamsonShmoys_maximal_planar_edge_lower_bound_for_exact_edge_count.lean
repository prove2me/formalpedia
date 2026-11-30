-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_edge_lower_bound_for_exact_edge_count
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-28T10:52:37.29682+00:00
-- url     : https://prove2.me/submissions/a52baf88-6f4b-47fa-84e3-5be46d7db115

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_d5.hex_11.Thm_WilliamsonShmoys_maximal_planar_euler_triangle_face_count

open WilliamsonShmoys

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : HasPlanarDrawingOn K)
    (hCard : 3 ≤ Fintype.card V)
    (hMax : ∀ L : SimpleGraph V, K ≤ L → HasPlanarDrawingOn L → L = K) :
    3 * Fintype.card V - 6 ≤ K.edgeSet.ncard := by
  obtain ⟨f, hEuler, hFaces⟩ :=
    WilliamsonShmoys.maximal_planar_euler_triangle_face_count K hK hMax hCard
  omega