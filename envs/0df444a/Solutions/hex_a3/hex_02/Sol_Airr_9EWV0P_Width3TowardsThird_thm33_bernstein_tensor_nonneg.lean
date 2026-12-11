-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm33_bernstein_tensor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:30:40.001215+00:00
-- url     : https://prove2.me/submissions/5be8b7f2-4e21-4284-a50e-dc8459e5966c

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
