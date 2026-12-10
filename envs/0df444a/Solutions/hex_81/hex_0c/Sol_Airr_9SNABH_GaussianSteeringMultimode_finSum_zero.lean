-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.finSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:22:37.898124+00:00
-- url     : https://prove2.me/submissions/41129889-15ed-45fd-af36-b0d5331d6ab9

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_41.hex_f9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_congr
import Theorems.hex_52.hex_d4.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_zero
import Theorems.hex_60.hex_77.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_refl
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution : ∀ (n : Nat), finSum n (fun _ => (0 : RatQ)) ≈ 0
  | 0 => RatQ.equiv_refl _
  | n + 1 => RatQ.equiv_trans (RatQ.add_congr (solution n) (RatQ.equiv_refl 0)) (RatQ.add_zero 0)
