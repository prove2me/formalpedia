-- Prove2me | solution 1 for SquareMaximality.Dual.unitSquareSWVertex_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:18:07.39316+00:00
-- url     : https://prove2.me/submissions/e00b4da1-32e2-497f-b54b-0d0fff021a00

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
    coord (unitSquareSWVertex h) = z :=
  Classical.choose_spec (ContainsUnitSquare.exists_vertex_of_corner
    (w := z) h ⟨by omega, by omega, by omega, by omega⟩)
end SquareMaximality.Dual
