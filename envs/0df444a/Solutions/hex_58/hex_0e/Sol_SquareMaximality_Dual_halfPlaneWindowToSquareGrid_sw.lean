-- Prove2me | solution 1 for SquareMaximality.Dual.halfPlaneWindowToSquareGrid_sw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:34:22.02817+00:00
-- url     : https://prove2.me/submissions/8b26c6ed-0b9d-43b8-8fe4-8babdef966ef

import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_40.hex_3c.Def_SquareMaximality_Dual_TappWindowScan
import Theorems.hex_fa.hex_12.Thm_SquareMaximality_Dual_squareScanCurrent_containsUnitSquare
import Theorems.hex_55.hex_6d.Thm_SquareMaximality_Dual_unitSquareSWVertex_coord


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) (d : SquareScanShift n X Y) :
    halfPlaneWindowToSquareGrid z hx hy hX hY d
        (halfPlaneWindowSW z X Y (by omega) (by omega)) =
      unitSquareSWVertex
        (squareScanCurrent_containsUnitSquare z hx hy hX hY d) := by
  apply (squareGridCoord n).injective
  rw [unitSquareSWVertex_coord]
  rfl
end SquareMaximality.Dual
