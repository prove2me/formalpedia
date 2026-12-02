-- Prove2me | solution 1 for SquareMaximality.Boundary.closedPlacementCount_encodedBoundaryVacancies_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:47:30.988163+00:00
-- url     : https://prove2.me/submissions/45b5d799-3b1d-48db-88dd-726d55be56c1

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Theorems.hex_b0.hex_ca.Thm_SquareMaximality_Boundary_closedPlacementCount_le
import Theorems.hex_97.hex_f1.Thm_SquareMaximality_Boundary_boundaryVacancies_subset
import Theorems.hex_50.hex_e1.Thm_SquareMaximality_Boundary_encodedVacancies_subset_grid
import Theorems.hex_0b.hex_8c.Thm_SquareMaximality_Boundary_slidingWindowInjection_encodedBoundaryVacancies


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S : ℕ) (A : Finset Point) (n : ℕ) :
    closedPlacementCount R S
      (boundaryVacancies R S (encodedVacancies R S A)) n ≤
      (boundaryVacancies R S (encodedVacancies R S A)).card *
          closedWordCount n +
        horizontalInternalRunCount R S
            (boundaryVacancies R S (encodedVacancies R S A)) *
          (∑ ω ∈ closedWords n, (spanX ω + 1)) +
        verticalInternalRunCount R S
            (boundaryVacancies R S (encodedVacancies R S A)) *
          (∑ ω ∈ closedWords n, (spanY ω + 1)) := by
  apply closedPlacementCount_le
  · exact (boundaryVacancies_subset R S _).trans
      (encodedVacancies_subset_grid R S A)
  · intro ω hω
    exact slidingWindowInjection_encodedBoundaryVacancies R S (spanX ω + 1) A
end SquareMaximality.Boundary
