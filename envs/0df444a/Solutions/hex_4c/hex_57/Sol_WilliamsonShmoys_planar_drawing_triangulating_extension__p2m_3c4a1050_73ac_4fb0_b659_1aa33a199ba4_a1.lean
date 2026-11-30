-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawing_triangulating_extension__p2m_3c4a1050_73ac_4fb0_b659_1aa33a199ba4_a1
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-11-01T16:58:29.578098+00:00
-- url     : https://prove2.me/submissions/072ba23a-c906-45e1-9085-a9223225815e

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
import Theorems.hex_9c.hex_e7.Thm_WilliamsonShmoys_exists_maximal_planar_supergraph__p2m_4c570e3e_7abb_4bee_95ce_463a755b298b_a2
import Theorems.hex_2a.hex_94.Thm_WilliamsonShmoys_edge_count_of_maximal_planar_drawing__p2m_4c570e3e_7abb_4bee_95ce_463a755b298b_a2

set_option autoImplicit false

open WilliamsonShmoys
theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn G) :
    letI : ∀ G : SimpleGraph V, DecidableRel G.Adj := fun G => Classical.decRel G.Adj
    ∃ H : SimpleGraph V, G ≤ H ∧ WilliamsonShmoys.HasPlanarDrawingOn H ∧
      3 * Fintype.card V - 6 = H.edgeFinset.card := by
  letI : ∀ K : SimpleGraph V, DecidableRel K.Adj := fun K => Classical.decRel K.Adj
  obtain ⟨H, hGH, hdrawH, hmax⟩ :=
    WilliamsonShmoys.exists_maximal_planar_supergraph__p2m_4c570e3e_7abb_4bee_95ce_463a755b298b_a2
      G hdraw
  have hcount :=
    WilliamsonShmoys.edge_count_of_maximal_planar_drawing__p2m_4c570e3e_7abb_4bee_95ce_463a755b298b_a2
      (V := V) hcard H hdrawH hmax
  exact ⟨H, hGH, hdrawH, hcount⟩