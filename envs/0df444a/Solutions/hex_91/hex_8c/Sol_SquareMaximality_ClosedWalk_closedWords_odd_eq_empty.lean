-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.closedWords_odd_eq_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:19:53.928548+00:00
-- url     : https://prove2.me/submissions/e231233c-3d43-43bd-b33d-800867251ed8

import Definitions.hex_d8.hex_38.Def_SquareMaximality_ClosedWalk_Basic
import Definitions.hex_32.hex_63.Def_SquareMaximality_ClosedWalk_Counts
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) : closedWords (2 * a + 1) = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨ω, hω⟩
  have hbalanced := (isClosed_iff_sign_sets_balanced ω).mp (mem_closedWords.mp hω)
  simp only [IsBalanced] at hbalanced
  omega
end SquareMaximality.ClosedWalk
