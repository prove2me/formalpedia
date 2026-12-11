-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm39_reg2_x_pos_at_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:33:06.455159+00:00
-- url     : https://prove2.me/submissions/6a2f1db3-4ab6-40c9-8591-9b231cf97ca6

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (y z : Int) (hy : 3 * y ≤ 3) (hz : 3 * z ≤ 3) :
    1 ≤ 3 - y - z := by omega
