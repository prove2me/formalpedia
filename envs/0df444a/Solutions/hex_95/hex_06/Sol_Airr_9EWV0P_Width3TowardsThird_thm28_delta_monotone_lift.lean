-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm28_delta_monotone_lift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:29:18.94394+00:00
-- url     : https://prove2.me/submissions/49ecc5ce-0845-48c7-9181-a74da2a3e861

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (LHS d d0 : Int) (hd : d ≤ d0) (hcert : d0 < LHS) :
    ¬ (LHS ≤ d) := by omega
