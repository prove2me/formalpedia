-- Prove2me | solution 1 for GlobalTheory.T.nilpotent_exp_injective_commuting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:13:20.852859+00:00
-- url     : https://prove2.me/submissions/f46a9e63-4b01-4fba-8218-063727501e73

import Mathlib
import Definitions.hex_dd.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpInjectiveCommuting
import Mathlib
import Definitions.hex_22.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpInjectiveCommutingStatement
import Theorems.hex_06.hex_b4.Thm_GlobalTheory_exp_injective_of_commute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [Ring A] [Algebra ℚ A] (a b : A), Commute a b → IsNilpotent a → IsNilpotent b → IsNilpotent.exp a = IsNilpotent.exp b → a = b := by
  first | exact @GlobalTheory.exp_injective_of_commute | exact GlobalTheory.exp_injective_of_commute | (intros; apply GlobalTheory.exp_injective_of_commute <;> assumption)
end _root_.GlobalTheory.T
