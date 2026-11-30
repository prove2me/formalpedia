-- Prove2me | solution 1 for GlobalTheory.T.finrank_range_le_sum_three_complements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:14:56.619615+00:00
-- url     : https://prove2.me/submissions/711b1052-e958-48d8-8ccd-fc941a82a02a

import Mathlib
import Definitions.hex_3c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankRangeLeSumThreeComplements
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_f2.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankRangeLeSumThreeComplementsStatement
import Theorems.hex_31.hex_da.Thm_GlobalTheory_BadShare_finrank_range_le_three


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
theorem _root_.solution : ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (P a b : Module.End ℂ M), Module.finrank ℂ (LinearMap.range P) ≤ Module.finrank ℂ (LinearMap.range (a * b * P)) + Module.finrank ℂ (LinearMap.range ((1 - a) * P)) + Module.finrank ℂ (LinearMap.range ((1 - b) * P)) := by
  first | exact @GlobalTheory.BadShare.finrank_range_le_three | exact GlobalTheory.BadShare.finrank_range_le_three | (intros; apply GlobalTheory.BadShare.finrank_range_le_three <;> assumption)
end _root_.GlobalTheory.T
