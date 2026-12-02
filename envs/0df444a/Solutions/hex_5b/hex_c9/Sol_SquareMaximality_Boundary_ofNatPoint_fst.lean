-- Prove2me | solution 1 for SquareMaximality.Boundary.ofNatPoint_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:12:13.345304+00:00
-- url     : https://prove2.me/submissions/cfe7ad75-d65f-4f89-9264-017fd50d51a7

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution (z : LatticePoint) : (ofNatPoint z).1 = (z.1 : ℤ) := rfl
end SquareMaximality.Boundary
