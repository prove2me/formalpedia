-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.matTrace_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:26:06.527541+00:00
-- url     : https://prove2.me/submissions/65328bb5-a5ec-4453-a510-0f69b46d5d4c

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_da.hex_71.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_comm
import Theorems.hex_c0.hex_af.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_congr
import Theorems.hex_43.hex_0a.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_swap

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {m n : Nat} (A : MatQ m n) (B : MatQ n m) :
    matTrace (matMul A B) ≈ matTrace (matMul B A) := by
  unfold matTrace matMul
  refine RatQ.equiv_trans (finSum_swap m n (fun i r => A i r * B r i)) ?_
  exact finSum_congr (fun r => finSum_congr (fun i => RatQ.mul_comm (A i r) (B r i)))
