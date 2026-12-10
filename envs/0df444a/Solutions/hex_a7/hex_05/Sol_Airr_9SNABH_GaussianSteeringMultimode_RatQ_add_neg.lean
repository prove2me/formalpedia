-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.add_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:19:59.055641+00:00
-- url     : https://prove2.me/submissions/8a53a323-5789-4baa-82b4-f24452fd5bd5

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a : RatQ) : a + (-a) ≈ 0 := by
  change (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * (1 : Int) = 0 * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
