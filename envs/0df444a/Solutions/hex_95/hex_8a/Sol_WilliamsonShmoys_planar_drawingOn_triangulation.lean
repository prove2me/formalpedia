-- Prove2me | solution 1 for WilliamsonShmoys.planar_drawingOn_triangulation
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-25T22:46:42.478659+00:00
-- url     : https://prove2.me/submissions/30908c87-08af-40e1-8296-caf6589e1237

import Definitions.hex_d1.hex_78.Def_WilliamsonShmoys_PlanarIndependentSetRAM
import Definitions.hex_6f.hex_5c.Def_WilliamsonShmoys_TriangularMap
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_7d.hex_73.Thm_WilliamsonShmoys_planar_drawingOn_maximal_extension
import Theorems.hex_87.hex_56.Thm_WilliamsonShmoys_maximal_planar_drawingOn_triangular_map

set_option autoImplicit false

theorem solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hV : 3 ≤ Fintype.card V) :
    ∃ (H : SimpleGraph V), G ≤ H ∧
      ∃ (m : Nat) (M : WilliamsonShmoys.TriangularMap H (Fin m)),
        2 * Fintype.card V = m + 4 := by
  obtain ⟨H, hGH, hH, hMax⟩ :=
    WilliamsonShmoys.planar_drawingOn_maximal_extension G hG hV
  exact ⟨H, hGH,
    WilliamsonShmoys.maximal_planar_drawingOn_triangular_map H hH hV hMax⟩