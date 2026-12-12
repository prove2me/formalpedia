-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm08_strict_milestone_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:48:02.124954+00:00
-- url     : https://prove2.me/submissions/dee1f326-75db-4377-9d82-c7afdb84ff4a

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution :
    dKS < dBFTLo ∧ dBFTLo < dBFTHi ∧ dBFTHi < dC6CubicHi ∧
    dC6CubicHi < dC7Cert ∧ dC7Cert < dC7Deg9Hi ∧ dC7Deg9Hi < d31 ∧
    d31 < d32 ∧ d32 < dThird := by decide
