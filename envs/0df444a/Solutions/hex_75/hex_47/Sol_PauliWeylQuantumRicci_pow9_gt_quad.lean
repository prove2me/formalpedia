-- Prove2me | solution 1 for PauliWeylQuantumRicci.pow9_gt_quad
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:37:12.416791+00:00
-- url     : https://prove2.me/submissions/33096507-3c13-4edf-8226-0a67a3e0c3aa

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (k : Nat) (hk : k ≥ 3) : 9 ^ k > 32 * k * k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m ≥ 3
    · have hih := ih hm
      have h9 : 9 ^ (m + 1) = 9 * 9 ^ m := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hlin : 9 * (32 * m * m) ≥ 32 * (m + 1) * (m + 1) := by
        have h1 : m * m ≥ 3 * m := Nat.mul_le_mul_right m hm
        have h2 : m * m ≥ 9 := by
          have := Nat.mul_le_mul hm hm
          omega
        have h_exp : 32 * (m + 1) * (m + 1) = 32 * (m * m) + 64 * m + 32 := by grind
        have h_lhs : 9 * (32 * m * m) = 288 * (m * m) := by grind
        omega
      have hmul : 9 * 9 ^ m ≥ 9 * (32 * m * m + 1) := Nat.mul_le_mul_left 9 hih
      omega
    · have hm2 : m = 2 := by omega
      subst hm2
      decide
