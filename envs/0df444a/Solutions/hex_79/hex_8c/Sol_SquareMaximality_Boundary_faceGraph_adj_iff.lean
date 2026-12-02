-- Prove2me | solution 1 for SquareMaximality.Boundary.faceGraph_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:21:55.132586+00:00
-- url     : https://prove2.me/submissions/f87b4b89-1874-4e65-8032-0741e3d86498

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution {U : Finset LatticePoint}
    (z w : {p // p ∈ U}) :
    (faceGraph U).Adj z w ↔ natManhattanDist z.1 w.1 = 1 :=
  Iff.rfl
end SquareMaximality.Boundary
