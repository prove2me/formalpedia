-- Prove2me | solution 2 for SquareMaximality.Boundary.det_fourIminusAdjacency_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:47:03.90164+00:00
-- url     : https://prove2.me/submissions/693209e1-0c44-4349-be0d-8e1e388ab49e

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
theorem solution :
    Matrix.det (fourIminusAdjacency (∅ : Finset LatticePoint)) = 1 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
