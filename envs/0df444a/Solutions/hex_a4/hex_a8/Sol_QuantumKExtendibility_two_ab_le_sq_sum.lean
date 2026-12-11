-- Prove2me | solution 1 for QuantumKExtendibility.two_ab_le_sq_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:28:50.165299+00:00
-- url     : https://prove2.me/submissions/632bd675-52f0-4968-a281-75bf9882d6e4

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0
import Theorems.hex_af.hex_f0.Thm_QuantumKExtendibility_int_sq_nonneg

open QuantumKExtendibility

theorem solution (a b : Int) : 2 * a * b ≤ a * a + b * b := by
  have h0 : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    have : 2 * a * b = a * b + a * b := by
      rw [Int.two_mul, Int.add_mul]
    omega
  omega
