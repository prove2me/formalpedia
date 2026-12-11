-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm27_monotone_in_S
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:29:07.195159+00:00
-- url     : https://prove2.me/submissions/496fa322-0d83-4a1e-8866-5f58f6825b1d

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (c1 c2 S_lo S : Int)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (h0 : 0 ≤ S_lo) (hS : S_lo ≤ S) :
    c1 * S_lo + c2 * (S_lo * S_lo) ≤ c1 * S + c2 * (S * S) := by
  have h1 : c1 * S_lo ≤ c1 * S := Int.mul_le_mul_of_nonneg_left hS hc1
  have hsq : S_lo * S_lo ≤ S * S :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hS h0)
                 (Int.mul_le_mul_of_nonneg_right hS (Int.le_trans h0 hS))
  have h2 : c2 * (S_lo * S_lo) ≤ c2 * (S * S) := Int.mul_le_mul_of_nonneg_left hsq hc2
  exact Int.add_le_add h1 h2
