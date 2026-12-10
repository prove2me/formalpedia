-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.neg_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:18:33.857621+00:00
-- url     : https://prove2.me/submissions/5b1baf41-caf2-42e4-ac60-61186c81de5e

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {a b : RatQ} (h : a ≈ b) : -a ≈ -b := by
  change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  unfold equiv at h
  rw [Int.neg_mul, Int.neg_mul, h]
