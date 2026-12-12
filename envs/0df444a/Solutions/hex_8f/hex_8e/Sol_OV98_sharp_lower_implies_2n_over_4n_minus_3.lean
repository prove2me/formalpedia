-- Prove2me | solution 1 for OV98.sharp_lower_implies_2n_over_4n_minus_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:58:59.829304+00:00
-- url     : https://prove2.me/submissions/57a334e5-6890-4d67-9bc8-416ccae8b4c7

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
import Theorems.hex_80.hex_15.Thm_OV98_int_pow_step

open OV98

theorem solution (n : Nat) (hn : 4 ≤ n) :
    64 * (n : Int) ^ 4 < (4 * (n : Int) - 3) * (16 * (n : Int) ^ 3 + 12 * (n : Int) ^ 2 + 11 * (n : Int) + 8) := by
  have h1 : (4 : Int) ≤ (n : Int) := by exact_mod_cast hn
  have hn0 : (0 : Int) ≤ (n : Int) := by omega
  have hexp :
      (4 * (n : Int) - 3) * (16 * (n : Int) ^ 3 + 12 * (n : Int) ^ 2 + 11 * (n : Int) + 8) =
      64 * (n : Int) ^ 4 + 8 * (n : Int) ^ 2 - (n : Int) - 24 := by
    rw [Int.sub_mul]
    simp only [Int.mul_add]
    have a4 : 4 * (n : Int) * (16 * (n : Int) ^ 3) = 64 * (n : Int) ^ 4 := by
      rw [Int.mul_assoc, Int.mul_left_comm (n : Int) 16, ← Int.mul_assoc, ← int_pow_step]; rfl
    have a3 : 4 * (n : Int) * (12 * (n : Int) ^ 2) = 48 * (n : Int) ^ 3 := by
      rw [Int.mul_assoc, Int.mul_left_comm (n : Int) 12, ← Int.mul_assoc, ← int_pow_step]; rfl
    have a2 : 4 * (n : Int) * (11 * (n : Int)) = 44 * (n : Int) ^ 2 := by
      rw [Int.mul_assoc, Int.mul_left_comm (n : Int) 11, ← Int.mul_assoc, Int.pow_succ, Int.pow_one]; rfl
    have b3 : 3 * (16 * (n : Int) ^ 3) = 48 * (n : Int) ^ 3 := by rw [← Int.mul_assoc]; rfl
    have b2 : 3 * (12 * (n : Int) ^ 2) = 36 * (n : Int) ^ 2 := by rw [← Int.mul_assoc]; rfl
    rw [a4, a3, a2, b3, b2]; omega
  rw [hexp]
  have h21 : 4 * (n : Int) ≤ (n : Int) ^ 2 := by
    rw [Int.pow_succ, Int.pow_one]
    exact Int.mul_le_mul_of_nonneg_right h1 hn0
  omega
