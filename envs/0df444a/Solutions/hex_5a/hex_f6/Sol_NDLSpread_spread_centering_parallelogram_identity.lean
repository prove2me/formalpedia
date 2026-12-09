-- Prove2me | solution 1 for NDLSpread.spread_centering_parallelogram_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:15:31.305968+00:00
-- url     : https://prove2.me/submissions/ff979a35-71af-4d13-9a57-62c89ed97b7b

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem solution (d2 dn M : Int) :
    2 * ((d2 - M) * (d2 - M) + (dn - M) * (dn - M)) =
      (dn - d2) * (dn - d2) + (dn + d2 - 2 * M) * (dn + d2 - 2 * M) := by
  have e1 : (d2 - M) * (d2 - M) = d2 * d2 - 2 * d2 * M + M * M := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm M d2, Int.mul_assoc 2 d2 M]; omega
  have e2 : (dn - M) * (dn - M) = dn * dn - 2 * dn * M + M * M := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm M dn, Int.mul_assoc 2 dn M]; omega
  have e3 : (dn - d2) * (dn - d2) = dn * dn - 2 * dn * d2 + d2 * d2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm d2 dn, Int.mul_assoc 2 dn d2]; omega
  have e4 : (dn + d2 - 2 * M) * (dn + d2 - 2 * M) =
      dn * dn + 2 * dn * d2 + d2 * d2 - 4 * dn * M - 4 * d2 * M + 4 * (M * M) := by
    have a1 : (dn + d2 - 2 * M) * (dn + d2 - 2 * M) =
        (dn + d2) * (dn + d2) - (dn + d2) * (2 * M) - (2 * M) * (dn + d2) + (2 * M) * (2 * M) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have a2 : (dn + d2) * (dn + d2) = dn * dn + 2 * dn * d2 + d2 * d2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm d2 dn, Int.mul_assoc 2 dn d2]; omega
    have a3 : (dn + d2) * (2 * M) = 2 * dn * M + 2 * d2 * M := by
      rw [Int.add_mul, ← Int.mul_assoc dn 2 M, Int.mul_comm dn 2, ← Int.mul_assoc d2 2 M, Int.mul_comm d2 2]
    have a4 : (2 * M) * (dn + d2) = 2 * dn * M + 2 * d2 * M := by
      rw [Int.mul_comm (2 * M) (dn + d2), a3]
    have a5 : (2 * M) * (2 * M) = 4 * (M * M) := by
      rw [Int.mul_assoc 2 M (2 * M), Int.mul_left_comm M 2 M, ← Int.mul_assoc 2 2 (M * M)]; rfl
    have a6 : 4 * dn * M = 2 * dn * M + 2 * dn * M := by
      have h4 : (4 : Int) = 2 + 2 := rfl
      rw [h4, Int.add_mul, Int.add_mul]
    have a7 : 4 * d2 * M = 2 * d2 * M + 2 * d2 * M := by
      have h4 : (4 : Int) = 2 + 2 := rfl
      rw [h4, Int.add_mul, Int.add_mul]
    rw [a1, a2, a3, a4, a5, a6, a7]
    omega
  have b1 : 4 * dn * M = 2 * dn * M + 2 * dn * M := by
    have h4 : (4 : Int) = 2 + 2 := rfl
    rw [h4, Int.add_mul, Int.add_mul]
  have b2 : 4 * d2 * M = 2 * d2 * M + 2 * d2 * M := by
    have h4 : (4 : Int) = 2 + 2 := rfl
    rw [h4, Int.add_mul, Int.add_mul]
  rw [e1, e2, e3, e4, b1, b2]
  omega
