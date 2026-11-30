-- Prove2me | solution 1 for AndricaConjecture.andrica_record_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T19:06:10.771993+00:00
-- url     : https://prove2.me/submissions/d00504f1-f962-4345-ab8b-89b11a617ede
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_0d.hex_1b.Thm_LefebvreVariations_prime_gap_lt_1551_below_2pow64
import Theorems.hex_68.hex_1b.Thm_AndricaConjecture_andrica_record_gap_above_2pow64

open AndricaConjecture

/-- Andrica's gap inequality at a first-occurrence maximal gap above `B`.
Split at `2^64`, the end of the exhaustive maximal-gap computation range. Below
`2^64` every gap is `< 1551`, hence at most `1550`, while `p_n > B` makes
`2√p_n + 1` far larger than `1550`. Above `2^64` the record-gap statement is the
genuinely open asymptotic tail. -/
theorem solution (n : Nat)
    (hn : 18361375334787046697 < Nat.nth Nat.Prime n)
    (hrec : ∀ m : Nat, m < n →
      Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m <
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n) :
    (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : Real) <
      2 * Real.sqrt (Nat.nth Nat.Prime n : Real) + 1 := by
  by_cases hlt : Nat.nth Nat.Prime n < 2 ^ 64
  · have hgap :=
      LefebvreVariations.prime_gap_lt_1551_below_2pow64 n hlt
    have hgap_le :
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ≤ 1550 := by
      omega
    have hgapR :
        ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) ≤ 1550 := by
      exact_mod_cast hgap_le
    have hp_big : (1000000 : ℕ) < Nat.nth Nat.Prime n := by
      have hB : (1000000 : ℕ) < 18361375334787046697 := by norm_num
      omega
    have hsqrt : (1000 : ℝ) < Real.sqrt (Nat.nth Nat.Prime n : ℝ) := by
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1000)]
      norm_num
      exact hp_big
    have h1550 :
        (1550 : ℝ) < 2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ) + 1 := by
      linarith
    have hle : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
      le_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime
        (Nat.lt_succ_self n))
    have hcast :
        ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) =
          (Nat.nth Nat.Prime (n + 1) : ℝ) -
            (Nat.nth Nat.Prime n : ℝ) :=
      Nat.cast_sub hle
    rw [← hcast]
    exact lt_of_le_of_lt hgapR h1550
  · exact AndricaConjecture.andrica_record_gap_above_2pow64 n
      (le_of_not_gt hlt) hrec
