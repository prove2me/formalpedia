-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.pow_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:38:17.273311+00:00
-- url     : https://prove2.me/submissions/1db85f07-b763-427c-9fbf-f5e4751aa0e7

import Mathlib
import Definitions.hex_af.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinChar
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
import Definitions.hex_38.hex_78.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinFld

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Algebra (ZMod g) K]
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution {z : K} {d : ℕ} (h : z ^ g ^ d = z) (k : ℕ) : z ^ g ^ (d * k) = z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]
end UpperTheory.Zero.LLC.CharacterSumPairs
