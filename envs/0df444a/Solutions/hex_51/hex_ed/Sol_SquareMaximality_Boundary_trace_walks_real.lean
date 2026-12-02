-- Prove2me | solution 1 for SquareMaximality.Boundary.trace_walks_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:51:23.967151+00:00
-- url     : https://prove2.me/submissions/76e34a74-c1f3-46c5-b2ae-4c2b4b2c94d5

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Theorems.hex_96.hex_46.Thm_SquareMaximality_Boundary_closedFaceWalkCount_eq_unmarked_add_closedPlacementCount
import Theorems.hex_4f.hex_31.Thm_SquareMaximality_Boundary_trace_adjMatrix_pow_real_eq_closedFaceWalkCount


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    Matrix.trace ((faceGraph (faceIndices R S)).adjMatrix ℝ ^ n) -
      Matrix.trace ((faceGraph (unmarkedFaces R S V)).adjMatrix ℝ ^ n) =
        (closedPlacementCount R S V n : ℝ) := by
  rw [trace_adjMatrix_pow_real_eq_closedFaceWalkCount,
    trace_adjMatrix_pow_real_eq_closedFaceWalkCount]
  have h := closedFaceWalkCount_eq_unmarked_add_closedPlacementCount R S V n
  have hr : (closedFaceWalkCount (faceIndices R S) n : ℝ) =
      (closedFaceWalkCount (unmarkedFaces R S V) n : ℝ) +
        (closedPlacementCount R S V n : ℝ) := by
    exact_mod_cast h
  linarith
end SquareMaximality.Boundary
