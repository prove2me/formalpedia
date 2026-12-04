-- Prove2me | solution 1 for WilliamsonShmoys.planar_graph_edge_extension__p2m_126bf562_f451_4e0b_b87e_ef5c21746e7b_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:56:33.636279+00:00
-- url     : https://prove2.me/submissions/6b691549-8f61-4c63-81e5-c0cba9d9ede1

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
import Theorems.hex_0c.hex_e6.Thm_WilliamsonShmoys_WilliamsonShmoys_planar_graph_edge_extension__p2m_126bf562_f451_4e0b_b87e_ef5c21746e7b_a6

open WilliamsonShmoys
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hP : HasPlanarDrawingOn P)
    (hEdge : (letI : DecidableRel P.Adj := Classical.decRel P.Adj;
      P.edgeFinset.card + 6 < 3 * Fintype.card V)) :
    ∃ Q : SimpleGraph V, P ≤ Q ∧ ¬ Q ≤ P ∧ HasPlanarDrawingOn Q := by
  first
  | exact (WilliamsonShmoys.WilliamsonShmoys_planar_graph_edge_extension__p2m_126bf562_f451_4e0b_b87e_ef5c21746e7b_a6 P hV hP hEdge)
  | (intros; exact (WilliamsonShmoys.WilliamsonShmoys_planar_graph_edge_extension__p2m_126bf562_f451_4e0b_b87e_ef5c21746e7b_a6 P hV hP hEdge))
  | (apply WilliamsonShmoys.WilliamsonShmoys_planar_graph_edge_extension__p2m_126bf562_f451_4e0b_b87e_ef5c21746e7b_a6 <;> first | assumption | infer_instance)
