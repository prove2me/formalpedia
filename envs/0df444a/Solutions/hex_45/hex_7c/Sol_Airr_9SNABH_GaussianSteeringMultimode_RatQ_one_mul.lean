-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.one_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:21:01.939951+00:00
-- url     : https://prove2.me/submissions/89995fb0-29a7-43b8-b61f-f1cfefea0c65

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_da.hex_71.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_comm
import Theorems.hex_4a.hex_61.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_one

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a : RatQ) : 1 * a ≈ a := equiv_trans (mul_comm 1 a) (mul_one a)
