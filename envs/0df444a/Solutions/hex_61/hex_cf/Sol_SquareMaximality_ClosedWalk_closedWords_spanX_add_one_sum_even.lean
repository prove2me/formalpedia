-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.closedWords_spanX_add_one_sum_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:39:55.428664+00:00
-- url     : https://prove2.me/submissions/6961cf68-4add-4068-9047-ef57d44f2d9c

import Definitions.hex_de.hex_90.Def_SquareMaximality_ClosedWalk_VerticalCount
import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
import Theorems.hex_31.hex_c9.Thm_SquareMaximality_ClosedWalk_closedSubtype_visitedX_sum
import Theorems.hex_76.hex_e4.Thm_SquareMaximality_ClosedWalk_card_visitedX_eq_spanX_add_one


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) :
    ∑ ω ∈ closedWords (2 * a), (spanX ω + 1) =
      Nat.choose (2 * (2 * a)) (2 * a) := by
  calc
    (∑ ω ∈ closedWords (2 * a), (spanX ω + 1)) =
        ∑ ω ∈ closedWords (2 * a), (visitedX ω).card := by
      apply Finset.sum_congr rfl
      intro ω _
      exact (card_visitedX_eq_spanX_add_one ω).symm
    _ = ∑ ω : { ω : Word (2 * a) // ω ∈ closedWords (2 * a) },
          (visitedX ω.1).card := (Finset.sum_coe_sort _ _).symm
    _ = ∑ ω : { ω : Word (2 * a) // IsClosed ω }, (visitedX ω.1).card := by
      symm
      apply Fintype.sum_equiv (closedSubtypeEquivMem (2 * a))
      intro ω
      rfl
    _ = Nat.choose (2 * (2 * a)) (2 * a) := closedSubtype_visitedX_sum a
end SquareMaximality.ClosedWalk
