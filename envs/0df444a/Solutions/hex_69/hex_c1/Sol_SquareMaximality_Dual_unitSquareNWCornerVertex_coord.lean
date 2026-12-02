-- Prove2me | solution 1 for SquareMaximality.Dual.unitSquareNWCornerVertex_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:18:24.264191+00:00
-- url     : https://prove2.me/submissions/09394366-4f2e-4f47-85f9-96028f09ee4e

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) :
    coord (unitSquareNWCornerVertex h) = (z.1, z.2 + 1) :=
  Classical.choose_spec (ContainsUnitSquare.exists_vertex_of_corner
    (w := (z.1, z.2 + 1)) h
      ⟨by omega, by omega, by omega, by omega⟩)
end SquareMaximality.Dual
