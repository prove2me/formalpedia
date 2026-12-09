-- Prove2me | solution 2 for DistanceKemeny.equilateral_stability_pointwise_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:09:58.954926+00:00
-- url     : https://prove2.me/submissions/a71179e3-73d1-484a-8765-18a3b8a0ea25

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem solution (a b d M : Int) :
    b * b * (M * M) - 2 * a * b * M * d + a * a * (d * d) = (a * d - b * M) * (a * d - b * M) := by
  have e1 : (a * d - b * M) * (a * d - b * M) =
      (a * d) * (a * d) - (a * d) * (b * M) - (b * M) * (a * d) + (b * M) * (b * M) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2 : (a * d) * (a * d) = a * a * (d * d) := by
    rw [Int.mul_assoc a d (a * d), Int.mul_left_comm d a d, ← Int.mul_assoc a a (d * d)]
  have e3 : (b * M) * (b * M) = b * b * (M * M) := by
    rw [Int.mul_assoc b M (b * M), Int.mul_left_comm M b M, ← Int.mul_assoc b b (M * M)]
  have e4 : (a * d) * (b * M) = a * b * M * d := by
    rw [Int.mul_assoc a d (b * M), Int.mul_left_comm d b M, Int.mul_comm d M,
        ← Int.mul_assoc b M d, ← Int.mul_assoc a (b * M) d, ← Int.mul_assoc a b M]
  have e5 : (b * M) * (a * d) = a * b * M * d := by
    rw [Int.mul_comm (b * M) (a * d), e4]
  have e6 : 2 * a * b * M * d = a * b * M * d + a * b * M * d := by
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
  rw [e1, e2, e3, e4, e5, e6]
  omega
