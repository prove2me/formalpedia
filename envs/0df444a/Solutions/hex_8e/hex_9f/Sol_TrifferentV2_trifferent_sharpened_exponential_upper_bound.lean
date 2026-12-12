-- Prove2me | solution 1 for TrifferentV2.trifferent_sharpened_exponential_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:33:44.991364+00:00
-- url     : https://prove2.me/submissions/09b0f864-a2e1-40c5-845e-52fbb2497010

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_d1.hex_8a.Thm_TrifferentV2_trifferent_len1_le_3
import Theorems.hex_12.hex_ce.Thm_TrifferentV2_trifferent_recursive_three_halves_bound

open TrifferentV2 TrifferentV2.F9

theorem solution :
    (∀ C, IsTrifferentCode 2 C → C.length ≤ 4) ∧
    (∀ C, IsTrifferentCode 3 C → C.length ≤ 6) ∧
    (∀ C, IsTrifferentCode 4 C → C.length ≤ 9) ∧
    (∀ k : Nat, ∀ C, IsTrifferentCode (k + 2) C → C.length * 2 ^ k ≤ 4 * 3 ^ k) := by
  have h2 : ∀ C, IsTrifferentCode 2 C → C.length ≤ 4 := by
    intro C hC
    have h := trifferent_recursive_three_halves_bound 1 3 (by omega) trifferent_len1_le_3 C hC
    omega
  have h3 : ∀ C, IsTrifferentCode 3 C → C.length ≤ 6 := by
    intro C hC
    have h := trifferent_recursive_three_halves_bound 2 4 (by omega) h2 C hC
    omega
  have h4 : ∀ C, IsTrifferentCode 4 C → C.length ≤ 9 := by
    intro C hC
    have h := trifferent_recursive_three_halves_bound 3 6 (by omega) h3 C hC
    omega
  have hind : ∀ k : Nat, ∀ C, IsTrifferentCode (k + 2) C → C.length * 2 ^ k ≤ 4 * 3 ^ k := by
    intro k
    induction k with
    | zero =>
      intro C hC
      simpa using h2 C hC
    | succ k ih =>
      intro C hC
      have hB_ge : (4 * 3 ^ k) / 2 ^ k ≥ 2 := by
        have h3ge2 : 3 ^ k ≥ 2 ^ k := Nat.pow_le_pow_left (by omega) k
        have hpos : 2 ^ k > 0 := Nat.pow_pos (by omega)
        have hmul : 2 * 2 ^ k ≤ 4 * 3 ^ k := by
          have : 2 * 2 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_left 2 h3ge2
          omega
        exact (Nat.le_div_iff_mul_le hpos).mpr hmul
      have hstep : ∀ D, IsTrifferentCode (k + 2) D → D.length ≤ (4 * 3 ^ k) / 2 ^ k := by
        intro D hD
        have hpos : 2 ^ k > 0 := Nat.pow_pos (by omega)
        exact (Nat.le_div_iff_mul_le hpos).mpr (ih D hD)
      have hrec := trifferent_recursive_three_halves_bound (k + 2) ((4 * 3 ^ k) / 2 ^ k)
        hB_ge hstep C hC
      have hdiv_le : ((4 * 3 ^ k) / 2 ^ k) * 2 ^ k ≤ 4 * 3 ^ k := Nat.div_mul_le_self _ _
      have hmul1 : 2 * C.length * 2 ^ k ≤ 3 * ((4 * 3 ^ k) / 2 ^ k) * 2 ^ k :=
        Nat.mul_le_mul_right (2 ^ k) hrec
      have hmul2 : 3 * ((4 * 3 ^ k) / 2 ^ k) * 2 ^ k ≤ 3 * (4 * 3 ^ k) := by
        calc 3 * ((4 * 3 ^ k) / 2 ^ k) * 2 ^ k
            = 3 * (((4 * 3 ^ k) / 2 ^ k) * 2 ^ k) := by rw [Nat.mul_assoc]
          _ ≤ 3 * (4 * 3 ^ k) := Nat.mul_le_mul_left 3 hdiv_le
      have hEqL : C.length * 2 ^ (k + 1) = 2 * C.length * 2 ^ k := by
        rw [Nat.pow_succ]; grind
      have hEqR : 4 * 3 ^ (k + 1) = 3 * (4 * 3 ^ k) := by
        rw [Nat.pow_succ]; grind
      omega
  exact ⟨h2, h3, h4, hind⟩
