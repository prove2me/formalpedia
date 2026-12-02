-- Prove2me | solution 1 for SquareMaximality.Boundary.closedFaceWalkCount_eq_unmarked_add_closedPlacementCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:50:28.88605+00:00
-- url     : https://prove2.me/submissions/32b81e30-8878-4fa8-b3b7-944d71b5524b

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Theorems.hex_f6.hex_00.Thm_SquareMaximality_Boundary_card_rootedFaceWalks_eq_closedFaceWalkCount
import Theorems.hex_26.hex_44.Thm_SquareMaximality_Boundary_card_closedWordPlacements_eq_closedPlacementCount
import Theorems.hex_53.hex_46.Thm_SquareMaximality_Boundary_card_fullFaceWalks_eq_unmarked_add_meeting

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    closedFaceWalkCount (faceIndices R S) n =
      closedFaceWalkCount (unmarkedFaces R S V) n +
        closedPlacementCount R S V n := by
  have hpart := card_fullFaceWalks_eq_unmarked_add_meeting R S V n
  rw [card_rootedFaceWalks_eq_closedFaceWalkCount,
    card_rootedFaceWalks_eq_closedFaceWalkCount] at hpart
  have hequiv := Fintype.card_congr
    (closedWordPlacementsEquivMarkedMeeting R S V n)
  rw [card_closedWordPlacements_eq_closedPlacementCount] at hequiv
  omega
end SquareMaximality.Boundary
