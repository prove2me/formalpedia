-- Prove2me | solution 1 for WilliamsonShmoys.maximalPlanar_edge_count_lower_bound__p2m_12371c70_d6b7_41aa_8516_3639658d867c_a2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:16:45.342896+00:00
-- url     : https://prove2.me/submissions/bcbbdc79-e864-48b0-a0fc-bb57cbe6f1d2

import Theorems.hex_0c.hex_d4.Thm_WilliamsonShmoys_maximal_planar_drawing_edge_lower_bound__p2m_1b8ea8dd_99bc_4e7e_aeca_9707a03ee4e9_a1
import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V)
    (hN : WilliamsonShmoys.HasPlanarDrawingOn N)
    (hMax : ∀ K : SimpleGraph V,
      N.edgeSet ⊆ K.edgeSet →
      WilliamsonShmoys.HasPlanarDrawingOn K →
      K.edgeSet = N.edgeSet)
    (hCard : 3 ≤ Fintype.card V) :
    3 * Fintype.card V ≤ N.edgeSet.ncard + 6 := by
  exact (_root_.WilliamsonShmoys.maximal_planar_drawing_edge_lower_bound__p2m_1b8ea8dd_99bc_4e7e_aeca_9707a03ee4e9_a1 N hN hCard hMax)
