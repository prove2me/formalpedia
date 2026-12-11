-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm32_bernstein_1d_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:30:22.342136+00:00
-- url     : https://prove2.me/submissions/6578d118-7221-4076-a063-81ff3259d242

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P
import Theorems.hex_02.hex_35.Thm_Airr_9EWV0P_Width3TowardsThird_thm31_int_pow_nonneg

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (c u S : Int) (k r : Nat)
    (hc : 0 ≤ c) (hu0 : 0 ≤ u) (huS : u ≤ S) :
    0 ≤ c * (u ^ k * (S - u) ^ r) :=
  Int.mul_nonneg hc (Int.mul_nonneg (thm31_int_pow_nonneg u k hu0) (thm31_int_pow_nonneg (S - u) r (by omega)))
