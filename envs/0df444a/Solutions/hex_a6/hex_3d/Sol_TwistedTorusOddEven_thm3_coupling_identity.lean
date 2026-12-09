-- Prove2me | solution 1 for TwistedTorusOddEven.thm3_coupling_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:15:53.724187+00:00
-- url     : https://prove2.me/submissions/f997fc7e-e125-4d7a-b505-1e8577728b0c

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN

open TwistedTorusOddEven

theorem solution (p r : Int) :
    2 * (r * p * p + r * (r + 1) * p) + (r * r + 1) =
      2 * r * (p + 1) * (p + r) - (r * r - 1) := by
  have h1 : 2 * r * (p + 1) * (p + r) =
      2 * (r * p * p + r * (r + 1) * p) + 2 * (r * r) := by
    have ha : 2 * r * (p + 1) * (p + r) = 2 * (r * ((p + 1) * (p + r))) := by
      rw [Int.mul_assoc 2 r (p + 1), Int.mul_assoc 2 (r * (p + 1)), Int.mul_assoc r (p + 1)]
    have hb : (p + 1) * (p + r) = p * p + (r + 1) * p + r := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.add_mul, Int.one_mul]
      have hc : p * r = r * p := Int.mul_comm p r
      omega
    rw [ha, hb, Int.mul_add, Int.mul_add, Int.mul_add,
        ← Int.mul_assoc r p p, ← Int.mul_assoc r (r + 1) p]
  rw [h1]
  omega
