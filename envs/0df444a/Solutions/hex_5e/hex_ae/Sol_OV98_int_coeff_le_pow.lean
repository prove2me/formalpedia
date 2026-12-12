-- Prove2me | solution 1 for OV98.int_coeff_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:55:39.107815+00:00
-- url     : https://prove2.me/submissions/361f9136-9e88-4ae5-8f1a-031d536af440

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
import Theorems.hex_80.hex_15.Thm_OV98_int_pow_step

open OV98

theorem solution (n : Int) (a b : Int) (k : Nat)
    (hn : 0 ≤ n) (h : a ≤ b * n) :
    a * n ^ k ≤ b * n ^ (k + 1) := by
  rw [int_pow_step, ← Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_right h (Int.pow_nonneg hn)
