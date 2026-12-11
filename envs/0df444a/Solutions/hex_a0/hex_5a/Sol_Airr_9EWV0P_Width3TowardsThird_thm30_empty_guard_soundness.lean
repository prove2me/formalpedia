-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm30_empty_guard_soundness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:29:48.06223+00:00
-- url     : https://prove2.me/submissions/93d882a6-c030-4f9e-bb27-f49df2a81aba

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (lam S S_hi A_min : Int)
    (hlam : 0 ≤ lam) (hS : S ≤ S_hi) (hguard : lam * S_hi < A_min) :
    lam * S < A_min :=
  Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left hS hlam) hguard
