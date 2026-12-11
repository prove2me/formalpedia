-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm40_lambda_split_params
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:33:23.239865+00:00
-- url     : https://prove2.me/submissions/1663b64a-c0d0-47dc-b888-14c68f4a4181

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution :
    (21 : Int) + 29 = 50 ∧ 0 < (21 : Int) ∧ 0 < (29 : Int) := by decide
