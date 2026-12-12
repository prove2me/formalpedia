-- Prove2me | solution 1 for OV98.sharp_upper_exp_tail_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:56:40.561464+00:00
-- url     : https://prove2.me/submissions/8be05b13-d1a4-4c60-832b-04ae1838c284

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
import Theorems.hex_61.hex_a9.Thm_OV98_nat_coeff_le_pow

open OV98

theorem solution (n : Nat) (hn : 11 ≤ n) :
    16 * n ^ 3 * 2 ^ n < 5 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hn with hlt | heq
    · have hk11 : 11 ≤ k := by omega
      have hprev : 16 * k ^ 3 * 2 ^ k < 5 ^ k := ih hk11
      have hcube : 2 * (k + 1) ^ 3 ≤ 5 * k ^ 3 := by
        have h1 : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by
          simp [Nat.pow_succ, Nat.mul_add, Nat.add_mul]; omega
        have hk3 : 11 * k ^ 2 ≤ k ^ 3 := nat_coeff_le_pow k 11 2 hk11
        have hk2 : 11 * k ≤ k ^ 2 := by simpa using nat_coeff_le_pow k 11 1 hk11
        omega
      have hstep : 16 * (k + 1) ^ 3 * 2 ^ (k + 1) ≤ 5 * (16 * k ^ 3 * 2 ^ k) := by
        have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp2]
        have hre : 16 * (k + 1) ^ 3 * (2 * 2 ^ k) = (2 * (k + 1) ^ 3) * (16 * 2 ^ k) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm ((k + 1) ^ 3) 2 (2 ^ k),
              ← Nat.mul_assoc 16 2, Nat.mul_comm 16 2, Nat.mul_assoc 2 16,
              Nat.mul_left_comm 16 ((k + 1) ^ 3), ← Nat.mul_assoc 2 ((k + 1) ^ 3)]
        have hre2 : 5 * (16 * k ^ 3 * 2 ^ k) = (5 * k ^ 3) * (16 * 2 ^ k) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc 5 16 (k ^ 3),
              Nat.mul_comm 16 (k ^ 3), ← Nat.mul_assoc 5 (k ^ 3) 16, Nat.mul_assoc (5 * k ^ 3)]
        rw [hre, hre2]
        exact Nat.mul_le_mul_right (16 * 2 ^ k) hcube
      have h5 : 5 * (16 * k ^ 3 * 2 ^ k) < 5 ^ (k + 1) := by
        have hp5 : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp5]
        exact Nat.mul_lt_mul_of_pos_left hprev (by decide)
      exact Nat.lt_of_le_of_lt hstep h5
    · have hk : k = 10 := by omega
      subst hk
      decide
