-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_map_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:21:49.613493+00:00
-- url     : https://prove2.me/submissions/4e0770e4-da71-4135-b129-83413d06c74b

import Theorems.hex_41.hex_ca.Thm_WilliamsonShmoys_maximal_planar_drawing_triangular_map_exists
import Definitions.hex_d1.hex_78.Def_WilliamsonShmoys_PlanarIndependentSetRAM
import Definitions.hex_6f.hex_5c.Def_WilliamsonShmoys_TriangularMap
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V)
    (hMax : ∀ K : SimpleGraph V, H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K ≤ H) :
    ∃ (m : Nat), Nonempty (WilliamsonShmoys.TriangularMap H (Fin m)) := by
  first | exact (_root_.WilliamsonShmoys.maximal_planar_drawing_triangular_map_exists H hH hV hMax) | apply _root_.WilliamsonShmoys.maximal_planar_drawing_triangular_map_exists <;> assumption
