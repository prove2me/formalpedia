-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.finSum_const_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:24:08.012519+00:00
-- url     : https://prove2.me/submissions/502afdd6-3c59-4a79-8cc0-2a1fa79ef038

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_41.hex_f9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_congr
import Theorems.hex_60.hex_77.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_refl
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution : ∀ (n : Nat), finSum n (fun _ => (1 : RatQ)) ≈ RatQ.ofInt (n : Int)
  | 0 => RatQ.equiv_refl _
  | n + 1 => by
      simp only [finSum]
      have ih := solution n
      refine RatQ.equiv_trans (RatQ.add_congr ih (RatQ.equiv_refl 1)) ?_
      change ((n : Int) * (1 : Nat) + 1 * (1 : Nat)) * (1 : Int) = ((n + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_add, Int.natCast_one, Int.mul_one, Nat.mul_one]
