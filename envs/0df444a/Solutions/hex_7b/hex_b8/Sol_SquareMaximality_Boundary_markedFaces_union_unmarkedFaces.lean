-- Prove2me | solution 1 for SquareMaximality.Boundary.markedFaces_union_unmarkedFaces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:26:11.312664+00:00
-- url     : https://prove2.me/submissions/591a7897-01ce-446c-ab83-5bd0f8b1dc57

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (V : Finset LatticePoint) :
    markedFaces R S V ∪ unmarkedFaces R S V = faceIndices R S := by
  classical
  rw [Finset.union_comm]
  exact Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
end SquareMaximality.Boundary
