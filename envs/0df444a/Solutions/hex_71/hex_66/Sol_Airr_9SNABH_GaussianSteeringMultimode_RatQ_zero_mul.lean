-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.zero_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:21:36.105332+00:00
-- url     : https://prove2.me/submissions/63c10211-fb17-403c-9c69-baa45f1af10f

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_da.hex_71.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_comm
import Theorems.hex_1f.hex_a1.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_zero

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a : RatQ) : 0 * a ≈ 0 := equiv_trans (mul_comm 0 a) (mul_zero a)
