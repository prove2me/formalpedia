-- Prove2me | solution 1 for TwistedTorusOddEven.thm3_lam0_schur_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:15:36.76429+00:00
-- url     : https://prove2.me/submissions/924b442d-1608-4789-b505-9f8afd32f087

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN

open TwistedTorusOddEven

theorem solution (p r : Int) :
    lam0 p r = 2 * r * (p + 1) * (p + r) - (p + 1) - (r * r - 1) := by
  unfold lam0
  have h1 : 2 * r * (p + 1) * (p + r) =
      r * (2 * p * p + 2 * p * r + 2 * p + r) + r * r := by
    have ha : 2 * r * (p + 1) * (p + r) = r * (2 * ((p + 1) * (p + r))) := by
      rw [Int.mul_comm 2 r, Int.mul_assoc r 2 (p + 1), Int.mul_assoc r (2 * (p + 1)),
          Int.mul_assoc 2 (p + 1) (p + r)]
    have hb : 2 * ((p + 1) * (p + r)) = (2 * p * p + 2 * p * r + 2 * p + r) + r := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_assoc 2 p p, Int.mul_assoc 2 p r]
      omega
    rw [ha, hb, Int.mul_add]
  rw [h1]
  omega
