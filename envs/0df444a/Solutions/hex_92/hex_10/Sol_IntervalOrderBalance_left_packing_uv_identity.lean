-- Prove2me | solution 1 for IntervalOrderBalance.left_packing_uv_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:24:06.679418+00:00
-- url     : https://prove2.me/submissions/731fd9a0-6b64-47de-9c96-46d1f0af0acc

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (a0 P m : Int) :
    2 * m * a0 * P - m * (m - 1) * a0 * a0 - P * (P + a0) =
    (m * a0 - P) * (P + a0 - m * a0) := by
  have h1 : (m * a0 - P) * (P + a0 - m * a0) =
      m * a0 * P + m * a0 * a0 - m * a0 * (m * a0) - P * P - P * a0 + P * (m * a0) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add]
    omega
  have h2 : m * (m - 1) * a0 * a0 = m * a0 * (m * a0) - m * a0 * a0 := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.sub_mul]
    have e1 : m * m * a0 * a0 = m * a0 * (m * a0) := by
      calc m * m * a0 * a0
          = m * (m * a0) * a0 := by rw [Int.mul_assoc m m a0]
        _ = m * ((m * a0) * a0) := by rw [Int.mul_assoc]
        _ = m * (a0 * (m * a0)) := by rw [Int.mul_comm (m * a0) a0]
        _ = m * a0 * (m * a0) := by rw [← Int.mul_assoc]
    omega
  have h3 : P * (P + a0) = P * P + P * a0 := Int.mul_add P P a0
  have h4 : 2 * m * a0 * P = m * a0 * P + P * (m * a0) := by
    rw [Int.mul_comm P (m * a0)]
    have : (2 : Int) * m = m + m := by omega
    rw [this, Int.add_mul, Int.add_mul]
  omega
