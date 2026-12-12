-- Prove2me | solution 2 for WalshScramble.trinomial_slice_sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:40:43.020978+00:00
-- url     : https://prove2.me/submissions/26b3d4b7-73b1-47cf-80ed-4fd4554ce575

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_ea.hex_e9.Thm_WalshScramble_central_binom_eq_twice_odd
import Theorems.hex_7b.hex_d4.Thm_WalshScramble_central_binom_sharp_bound

open WalshScramble

theorem solution (s : Nat) :
    trinomialSliceNum s * trinomialSliceNum s * (3 * (s + 1)) ≤ 8 * 4 ^ s := by
  by_cases hev : s % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, s = 2 * m := ⟨s / 2, by omega⟩
    subst hm
    have hmod : 2 * m % 2 = 0 := by omega
    have hdiv : 2 * m / 2 = m := by omega
    simp only [trinomialSliceNum, hmod, ite_true, hdiv]
    have hcb := central_binom_sharp_bound m
    have h1 : 3 * (2 * m + 1) ≤ 8 * (3 * m + 1) := by omega
    calc binom (2 * m) m * binom (2 * m) m * (3 * (2 * m + 1))
        ≤ binom (2 * m) m * binom (2 * m) m * (8 * (3 * m + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = 8 * (binom (2 * m) m * binom (2 * m) m * (3 * m + 1)) := by
          rw [Nat.mul_left_comm]
      _ ≤ 8 * 4 ^ (2 * m) := Nat.mul_le_mul_left 8 hcb
  · obtain ⟨m, hm⟩ : ∃ m, s = 2 * m + 1 := ⟨s / 2, by omega⟩
    subst hm
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp only [trinomialSliceNum, hmod, ite_false, hdiv]
    have heq := central_binom_eq_twice_odd m
    rw [← heq]
    have hcb := central_binom_sharp_bound (m + 1)
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m] at hcb
    have h3m : 3 * (m + 1) + 1 = 3 * m + 4 := by omega
    rw [h3m] at hcb
    have hpow : 4 ^ (2 * m + 2) = 4 * 4 ^ (2 * m + 1) := by
      have : 2 * m + 2 = (2 * m + 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hcb
    have hlin : 3 * (2 * m + 1 + 1) ≤ 2 * (3 * m + 4) := by omega
    calc binom (2 * m + 2) (m + 1) * binom (2 * m + 2) (m + 1) * (3 * (2 * m + 1 + 1))
        ≤ binom (2 * m + 2) (m + 1) * binom (2 * m + 2) (m + 1) * (2 * (3 * m + 4)) :=
          Nat.mul_le_mul_left _ hlin
      _ = 2 * (binom (2 * m + 2) (m + 1) * binom (2 * m + 2) (m + 1) * (3 * m + 4)) := by
          rw [Nat.mul_left_comm]
      _ ≤ 2 * (4 * 4 ^ (2 * m + 1)) := Nat.mul_le_mul_left 2 hcb
      _ = 8 * 4 ^ (2 * m + 1) := by rw [← Nat.mul_assoc]
