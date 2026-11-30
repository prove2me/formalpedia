-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.bd_ten
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:36:16.109104+00:00
-- url     : https://prove2.me/submissions/44aa2ced-123a-46b5-8e67-42bca71e3b95

import Mathlib
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Finset
namespace UpperTheory.Zero.LLC.CharacterSumPairs
private theorem pf10 : Nat.primeFactors 10 = {2, 5} := by norm_num [Nat.primeFactors, Nat.primeFactorsList]
end UpperTheory.Zero.LLC.CharacterSumPairs
end

set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution (g : ℕ) : bd g 10 = (g ^ 5 - 1) + (g ^ 2 - 1) := by simp [bd, pf10]
end UpperTheory.Zero.LLC.CharacterSumPairs
