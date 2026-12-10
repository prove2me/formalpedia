-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.matMul_congr_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:25:49.843673+00:00
-- url     : https://prove2.me/submissions/b0c51bf0-18d9-4ef0-b9c7-0ec6fcc721c4

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_60.hex_77.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_refl
import Theorems.hex_2e.hex_8b.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_congr
import Theorems.hex_c0.hex_af.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_congr

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {m k n : Nat} {A B : MatQ m k} (h : A ≈ₘ B) (C : MatQ k n) :
    matMul A C ≈ₘ matMul B C :=
  fun i _ => finSum_congr (fun r => RatQ.mul_congr (h i r) (RatQ.equiv_refl _))
