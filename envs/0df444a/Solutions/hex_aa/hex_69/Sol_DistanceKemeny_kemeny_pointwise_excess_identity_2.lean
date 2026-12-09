-- Prove2me | solution 2 for DistanceKemeny.kemeny_pointwise_excess_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:09:42.262954+00:00
-- url     : https://prove2.me/submissions/619aa598-8603-4d59-90ad-81225a92fbbc

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem solution (d M : Int) :
    M * M - d * (2 * M - d) = (d - M) * (d - M) := by
  have e1 : d * (2 * M - d) = 2 * d * M - d * d := by
    rw [Int.mul_sub, ← Int.mul_assoc d 2 M, Int.mul_comm d 2]
  have e2 : (d - M) * (d - M) = d * d - 2 * d * M + M * M := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm M d, Int.mul_assoc 2 d M]
    omega
  rw [e1, e2]
  omega
