-- Prove2me | solution 1 for SimplicialBrouwer.threshold_crossing_criterion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:42:40.188828+00:00
-- url     : https://prove2.me/submissions/cbe9204e-d426-41a2-8cd3-236a6ecc7c1e

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem solution (r k : Int) :
    2 * r * (r * (r + 1) * k) - 2 * (r - 1) * (r * (r + 1) * k) -
        (r - 1) * (r - 1) * (k * (k - 1)) =
      k * (2 * r * (r + 1) - (r - 1) * (r - 1) * (k - 1)) := by
  have t1 : 2 * r * (r * (r + 1) * k) - 2 * (r - 1) * (r * (r + 1) * k) =
      2 * (r * (r + 1) * k) := by
    rw [← Int.sub_mul]
    have hdiff : 2 * r - 2 * (r - 1) = 2 := by omega
    rw [hdiff]
  have t2 : 2 * (r * (r + 1) * k) = k * (2 * r * (r + 1)) := by
    rw [← Int.mul_assoc 2 (r * (r + 1)) k, Int.mul_comm (2 * (r * (r + 1))) k,
        ← Int.mul_assoc 2 r (r + 1)]
  have t3 : (r - 1) * (r - 1) * (k * (k - 1)) = k * ((r - 1) * (r - 1) * (k - 1)) := by
    rw [Int.mul_left_comm ((r - 1) * (r - 1)) k (k - 1)]
  rw [t1, t2, t3, ← Int.mul_sub]
