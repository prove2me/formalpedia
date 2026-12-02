-- Prove2me | solution 1 for SquareMaximality.Boundary.card_allUnmarkedFaceWalks_eq_rootedUnmarked
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:48:32.060149+00:00
-- url     : https://prove2.me/submissions/619fbb1e-00cf-4cac-9adf-271d8fccde7b

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Theorems.hex_21.hex_8d.Thm_SquareMaximality_Boundary_liftUnmarkedRootedWalk_restrictUnmarkedRootedWalk
import Theorems.hex_4b.hex_1c.Thm_SquareMaximality_Boundary_liftUnmarkedRootedWalk_injective

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution {R S n : ℕ}
    (V : Finset LatticePoint) :
    Fintype.card (AllUnmarkedFaceWalks R S V n) =
      Fintype.card (RootedFaceWalks (unmarkedFaces R S V) n) := by
  classical
  apply Nat.le_antisymm
  · apply Fintype.card_le_of_injective restrictUnmarkedRootedWalk
    intro a b h
    rw [← liftUnmarkedRootedWalk_restrictUnmarkedRootedWalk a,
      ← liftUnmarkedRootedWalk_restrictUnmarkedRootedWalk b, h]
  · exact Fintype.card_le_of_injective liftUnmarkedRootedWalk
      liftUnmarkedRootedWalk_injective
end SquareMaximality.Boundary
