-- Prove2me | solution 1 for GlobalTheory.T.squarefreeLabelTorusMass_rootsNotDistinct_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:42:34.064668+00:00
-- url     : https://prove2.me/submissions/02140fae-cde5-4d6c-b791-83f7f555354e

import Mathlib
import Definitions.hex_6a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassRootsNotDistinctLe
import Definitions.hex_d2.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SamePartIffOfNeZero
import Definitions.hex_65.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassRootsNotDistinctLeStatement
import Theorems.hex_0b.hex_7c.Thm_GlobalTheory_BadShare_mass_not_rootsApart_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime], ∀ N : ℕ, 2 ^ 12 ≤ g → (mass g N fun f => ¬ RootsApart g N f) ≤ 23 * Real.log g / Real.sqrt g := by
  first | exact @GlobalTheory.BadShare.mass_not_rootsApart_le | exact GlobalTheory.BadShare.mass_not_rootsApart_le | (intros; apply GlobalTheory.BadShare.mass_not_rootsApart_le <;> assumption)
end _root_.GlobalTheory.T
