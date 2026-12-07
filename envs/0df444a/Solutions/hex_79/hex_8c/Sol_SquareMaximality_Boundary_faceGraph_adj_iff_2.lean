-- Prove2me | solution 2 for SquareMaximality.Boundary.faceGraph_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:08:57.343109+00:00
-- url     : https://prove2.me/submissions/108402ac-476c-4236-a3aa-80d42aff5e61

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
theorem solution {U : Finset LatticePoint}
    (z w : {p // p ∈ U}) :
    (faceGraph U).Adj z w ↔ natManhattanDist z.1 w.1 = 1 := by 
  exact Iff.rfl
