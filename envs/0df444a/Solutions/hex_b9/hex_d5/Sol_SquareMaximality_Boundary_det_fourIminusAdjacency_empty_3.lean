-- Prove2me | solution 3 for SquareMaximality.Boundary.det_fourIminusAdjacency_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:02.115566+00:00
-- url     : https://prove2.me/submissions/5b5e4c38-43fb-4fd7-94f3-8e7c1a756bce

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold LatticePoint; first | rfl | simp_all | ring | omega | grind | aesop)
