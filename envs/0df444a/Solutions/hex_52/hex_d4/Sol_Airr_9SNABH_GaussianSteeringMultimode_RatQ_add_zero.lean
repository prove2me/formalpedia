-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.add_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:19:30.491585+00:00
-- url     : https://prove2.me/submissions/bb99d02a-4b4e-4272-b6cb-fbe5c260dfa8

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a : RatQ) : a + 0 ≈ a := by
  change (a.num * (1 : Nat) + 0 * (a.den : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp
