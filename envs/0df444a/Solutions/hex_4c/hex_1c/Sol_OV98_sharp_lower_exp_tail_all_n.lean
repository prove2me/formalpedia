-- Prove2me | solution 1 for OV98.sharp_lower_exp_tail_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:56:57.146734+00:00
-- url     : https://prove2.me/submissions/29766dad-66b9-4e9e-93f2-675035ce70e6

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
import Theorems.hex_61.hex_a9.Thm_OV98_nat_coeff_le_pow

open OV98

theorem solution (n : Nat) (hn : 34 ≤ n) :
    16384 * n ^ 6 * 2 ^ n < 5 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hn with hlt | heq
    · have hk34 : 34 ≤ k := by omega
      have hprev : 16384 * k ^ 6 * 2 ^ k < 5 ^ k := ih hk34
      have hdeg6 : 2 * (k + 1) ^ 6 ≤ 5 * k ^ 6 := by
        have h65 : 34 * k ^ 5 ≤ k ^ 6 := nat_coeff_le_pow k 34 5 hk34
        have h54 : 34 * k ^ 4 ≤ k ^ 5 := nat_coeff_le_pow k 34 4 hk34
        have h43 : 34 * k ^ 3 ≤ k ^ 4 := nat_coeff_le_pow k 34 3 hk34
        have h32 : 34 * k ^ 2 ≤ k ^ 3 := nat_coeff_le_pow k 34 2 hk34
        have h21 : 34 * k ≤ k ^ 2 := by simpa using nat_coeff_le_pow k 34 1 hk34
        have hexp : (k + 1) ^ 6 = k ^ 6 + 6 * k ^ 5 + 15 * k ^ 4 + 20 * k ^ 3 + 15 * k ^ 2 + 6 * k + 1 := by
          have h3 : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by simp [Nat.pow_succ, Nat.mul_add, Nat.add_mul]; omega
          have h6 : (k + 1) ^ 6 = (k + 1) ^ 3 * (k + 1) ^ 3 := by rw [← Nat.pow_add]
          rw [h6, h3]
          simp only [Nat.add_mul, Nat.mul_add]
          have p6 : k ^ 3 * k ^ 3 = k ^ 6 := by rw [← Nat.pow_add]
          have p5a : k ^ 3 * (3 * k ^ 2) = 3 * k ^ 5 := by rw [Nat.mul_left_comm, ← Nat.pow_add]
          have p5b : 3 * k ^ 2 * k ^ 3 = 3 * k ^ 5 := by rw [Nat.mul_assoc, ← Nat.pow_add]
          have p4a : k ^ 3 * (3 * k) = 3 * k ^ 4 := by rw [Nat.mul_left_comm, ← Nat.pow_succ]
          have p4b : 3 * k ^ 2 * (3 * k ^ 2) = 9 * k ^ 4 := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (k ^ 2) 3, ← Nat.mul_assoc, ← Nat.pow_add]
          have p4c : 3 * k * k ^ 3 = 3 * k ^ 4 := by rw [Nat.mul_assoc, Nat.mul_comm k (k ^ 3), ← Nat.pow_succ]
          have p3a : 3 * k ^ 2 * (3 * k) = 9 * k ^ 3 := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (k ^ 2) 3, ← Nat.mul_assoc, ← Nat.pow_succ]
          have p3b : 3 * k * (3 * k ^ 2) = 9 * k ^ 3 := by
            rw [Nat.mul_assoc, Nat.mul_left_comm k 3, ← Nat.mul_assoc, Nat.mul_comm k (k ^ 2), ← Nat.pow_succ]
          have p2a : 3 * k * (3 * k) = 9 * k ^ 2 := by
            rw [Nat.mul_assoc, Nat.mul_left_comm k 3, ← Nat.mul_assoc, Nat.pow_succ, Nat.pow_one]
          rw [p6, p5a, p5b, p4a, p4b, p4c, p3a, p3b, p2a]
          omega
        omega
      have hstep : 16384 * (k + 1) ^ 6 * 2 ^ (k + 1) ≤ 5 * (16384 * k ^ 6 * 2 ^ k) := by
        have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp2]
        have hre : 16384 * (k + 1) ^ 6 * (2 * 2 ^ k) = (2 * (k + 1) ^ 6) * (16384 * 2 ^ k) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm ((k + 1) ^ 6) 2 (2 ^ k),
              ← Nat.mul_assoc 16384 2, Nat.mul_comm 16384 2, Nat.mul_assoc 2 16384,
              Nat.mul_left_comm 16384 ((k + 1) ^ 6), ← Nat.mul_assoc 2 ((k + 1) ^ 6)]
        have hre2 : 5 * (16384 * k ^ 6 * 2 ^ k) = (5 * k ^ 6) * (16384 * 2 ^ k) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc 5 16384 (k ^ 6),
              Nat.mul_comm 16384 (k ^ 6), ← Nat.mul_assoc 5 (k ^ 6) 16384, Nat.mul_assoc (5 * k ^ 6)]
        rw [hre, hre2]
        exact Nat.mul_le_mul_right (16384 * 2 ^ k) hdeg6
      have h5 : 5 * (16384 * k ^ 6 * 2 ^ k) < 5 ^ (k + 1) := by
        have hp5 : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp5]
        exact Nat.mul_lt_mul_of_pos_left hprev (by decide)
      exact Nat.lt_of_le_of_lt hstep h5
    · have hk : k = 33 := by omega
      subst hk
      decide
