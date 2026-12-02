-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.bridgeSubtype_visited_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:30:58.801049+00:00
-- url     : https://prove2.me/submissions/534849b0-e866-4d39-9198-c4c59cf439be

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Theorems.hex_08.hex_99.Thm_SquareMaximality_ClosedWalk_card_markedBridge

section
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
private theorem card_markedBridge_eq_sum (a : ℕ) :
    Fintype.card (MarkedBridge a) =
      ∑ γ : { γ : OneWord (2 * a) // IsBridge γ }, (oneVisited γ.1).card := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro γ _
  exact Fintype.subtype_card (oneVisited γ.1) (fun _ => Iff.rfl)
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) :
    (∑ γ : { γ : OneWord (2 * a) // IsBridge γ }, (oneVisited γ.1).card) =
      2 ^ (2 * a) := by
  rw [← card_markedBridge_eq_sum, card_markedBridge]
end SquareMaximality.ClosedWalk
