-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm45_s8a_order_ideal_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:34:36.275852+00:00
-- url     : https://prove2.me/submissions/6aa0eeb6-e1fe-48ff-b759-b5849a73ded7

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (q z y qbc : Int) :
    (1 - q) * qbc + (q - (1 - q) * z) * y + (1 - q) * (y + qbc)
    = y + (1 - q) * (2 * qbc - z * y) := by
  have h1 : (q - (1 - q) * z) * y = q * y - (1 - q) * (z * y) := by
    rw [Int.sub_mul, Int.mul_assoc]
  have h2 : (1 - q) * (y + qbc) = (1 - q) * y + (1 - q) * qbc := Int.mul_add (1 - q) y qbc
  have h3 : q * y + (1 - q) * y = y := by
    rw [← Int.add_mul, show q + (1 - q) = 1 by omega, Int.one_mul]
  have h4 : (1 - q) * (2 * qbc - z * y) = 2 * ((1 - q) * qbc) - (1 - q) * (z * y) := by
    rw [Int.mul_sub]
    have h2m : (1 - q) * (2 * qbc) = 2 * ((1 - q) * qbc) := by
      rw [← Int.mul_assoc, Int.mul_comm (1 - q) 2, Int.mul_assoc]
    rw [h2m]
  rw [h1, h2, h4]; omega
