-- Prove2me | solution 1 for SquareMaximality.Boundary.trace_adjMatrix_pow_eq_closedFaceWalkCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:32:16.795722+00:00
-- url     : https://prove2.me/submissions/9c4203ed-df5e-4c09-bcdc-42b0831dd27e

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution
    (U : Finset LatticePoint) (n : ℕ) :
    Matrix.trace ((faceGraph U).adjMatrix ℕ ^ n) = closedFaceWalkCount U n := by
  classical
  rw [Matrix.trace, closedFaceWalkCount]
  apply Finset.sum_congr rfl
  intro z _
  exact SimpleGraph.adjMatrix_pow_apply_eq_card_walk n z z
end SquareMaximality.Boundary
