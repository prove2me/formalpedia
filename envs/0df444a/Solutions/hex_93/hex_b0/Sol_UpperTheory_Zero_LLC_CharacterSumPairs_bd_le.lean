-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.bd_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:36:04.48219+00:00
-- url     : https://prove2.me/submissions/84794364-1fd9-43f9-b5e5-453eca03f962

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
private theorem geom (g : ℕ) (hg : 2 ≤ g) (M : ℕ) : ∑ d ∈ range (M + 1), g ^ d ≤ 2 * g ^ M := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [ih, Nat.mul_le_mul_left (g ^ k) hg]
end UpperTheory.Zero.LLC.CharacterSumPairs
end

set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution (g n : ℕ) (hg : 2 ≤ g) (hn : 0 < n) : bd g n ≤ 2 * g ^ (n / 2) := by
  unfold bd
  have hsub : ∑ p ∈ n.primeFactors, (g ^ (n / p) - 1) ≤ ∑ p ∈ n.primeFactors, g ^ (n / p) :=
    Finset.sum_le_sum fun p _ => Nat.sub_le _ _
  have hinj : Set.InjOn (fun p => n / p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    have hp' := Nat.dvd_of_mem_primeFactors hp
    have hq' := Nat.dvd_of_mem_primeFactors hq
    simp only at hpq
    rw [← Nat.div_div_self hp' hn.ne', hpq, Nat.div_div_self hq' hn.ne']
  have himg : ∑ p ∈ n.primeFactors, g ^ (n / p)
      = ∑ d ∈ n.primeFactors.image (fun p => n / p), g ^ d :=
    (Finset.sum_image hinj).symm
  have hsubset : n.primeFactors.image (fun p => n / p) ⊆ range (n / 2 + 1) := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨p, hp, rfl⟩ := hd
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_left (Nat.prime_of_mem_primeFactors hp).two_le (by norm_num)
  calc _ ≤ _ := hsub
    _ = _ := himg
    _ ≤ ∑ d ∈ range (n / 2 + 1), g ^ d := Finset.sum_le_sum_of_subset hsubset
    _ ≤ 2 * g ^ (n / 2) := geom g hg (n / 2)
end UpperTheory.Zero.LLC.CharacterSumPairs
