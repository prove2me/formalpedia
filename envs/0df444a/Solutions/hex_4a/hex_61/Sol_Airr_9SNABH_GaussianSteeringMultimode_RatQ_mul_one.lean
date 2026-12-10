-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.mul_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:20:50.002774+00:00
-- url     : https://prove2.me/submissions/586bf6c4-d44d-4a2a-960f-29053d1dd131

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a : RatQ) : a * 1 ≈ a := by
  change (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp
