-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:49:50.056299+00:00
-- url     : https://prove2.me/submissions/c8e565c9-6ae2-452d-8cd6-443804fa26ad

import Mathlib
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
import Theorems.hex_93.hex_b0.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_le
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
private theorem two_pow (m : ℕ) (hm : 6 ≤ m) : 8 * m + 1 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega
end UpperTheory.Zero.LLC.CharacterSumPairs
end

set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution (g n : ℕ) (hg : 2 ≤ g) (hn : 12 ≤ n) : 2 * n * bd g n + 1 < g ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hm : 6 ≤ m := by omega
    have hb := bd_le g (2 * m) hg (by omega)
    rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)] at hb
    have hA : 8 * m + 1 ≤ g ^ m := le_trans (two_pow m hm) (Nat.pow_le_pow_left hg m)
    have hp : g ^ (2 * m) = g ^ m * g ^ m := by rw [two_mul, pow_add]
    rw [hp]
    generalize bd g (2 * m) = B at hb ⊢
    generalize g ^ m = A at hA hb ⊢
    nlinarith [Nat.mul_le_mul_left m hb, Nat.mul_le_mul_left A hA]
  · have hm : 6 ≤ m := by omega
    have hb := bd_le g (2 * m + 1) hg (by omega)
    have hd : (2 * m + 1) / 2 = m := by omega
    rw [hd] at hb
    have hA : 8 * m + 1 ≤ g ^ m := le_trans (two_pow m hm) (Nat.pow_le_pow_left hg m)
    have hp : g ^ (2 * m + 1) = g ^ m * g ^ m * g := by rw [pow_succ, two_mul, pow_add]
    rw [hp]
    generalize bd g (2 * m + 1) = B at hb ⊢
    generalize g ^ m = A at hA hb ⊢
    nlinarith [Nat.mul_le_mul_left m hb, Nat.mul_le_mul_left A hA, Nat.mul_le_mul_left (A * A) hg,
      Nat.mul_le_mul_right A hm]
end UpperTheory.Zero.LLC.CharacterSumPairs
