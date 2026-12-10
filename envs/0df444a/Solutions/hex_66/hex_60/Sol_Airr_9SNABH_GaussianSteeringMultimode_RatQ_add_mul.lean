-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.add_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:22:04.223171+00:00
-- url     : https://prove2.me/submissions/484c3f04-e5c1-4b94-80d6-9a4ea96776be

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_41.hex_f9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_congr
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_c6.hex_d9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_add
import Theorems.hex_da.hex_71.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_comm

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a b c : RatQ) : (a + b) * c ≈ a * c + b * c :=
  equiv_trans (mul_comm (a + b) c)
    (equiv_trans (mul_add c a b) (add_congr (mul_comm c a) (mul_comm c b)))
