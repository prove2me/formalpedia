-- Prove2me | solution 1 for CommutatorMagic.kaneko_diagonal_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:36:09.089892+00:00
-- url     : https://prove2.me/submissions/66fab670-7e16-4a7a-b709-62acb4364772

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (k m r nu : Int) :
    k * (k - 1) + k * (m - 2 * r + 2 + nu) - r * (m - r + 1 + nu)
    = -(r - k) * (m - r + 1 + k + nu) := by
  have lhs_exp : k * (k - 1) + k * (m - 2 * r + 2 + nu) - r * (m - r + 1 + nu)
      = k * k + k * m - 2 * (k * r) + k + k * nu - r * m + r * r - r - r * nu := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_sub]
    have t1 : k * (2 * r) = 2 * (k * r) := by ac_rfl
    rw [t1]; omega
  have rhs_exp : -(r - k) * (m - r + 1 + k + nu)
      = k * k + k * m - 2 * (k * r) + k + k * nu - r * m + r * r - r - r * nu := by
    have s1 : -(r - k) = k - r := by omega
    rw [s1, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_sub,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_sub]
    have t1 : r * k = k * r := Int.mul_comm r k
    rw [t1]; omega
  rw [lhs_exp, rhs_exp]
