-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm08_strict_milestone_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:27:03.460547+00:00
-- url     : https://prove2.me/submissions/2c998a2f-e68b-4d06-885c-86bb358e08ad

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution :
    dKS < dBFTLo ∧ dBFTLo < dBFTHi ∧ dBFTHi < dC6CubicHi ∧
    dC6CubicHi < dC7Cert ∧ dC7Cert < dC7Deg9Hi ∧ dC7Deg9Hi < d31 ∧
    d31 < d32 ∧ d32 < dThird := by decide
