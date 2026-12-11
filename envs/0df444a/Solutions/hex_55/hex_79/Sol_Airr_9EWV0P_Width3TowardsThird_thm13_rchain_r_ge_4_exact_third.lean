-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm13_rchain_r_ge_4_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:27:36.897225+00:00
-- url     : https://prove2.me/submissions/4c456b33-481c-43c9-a695-64d471744c12

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (r : Int) (hr : 4 ≤ r) :
    4 * (2 * r + 1) ≤ 9 * r := by omega
