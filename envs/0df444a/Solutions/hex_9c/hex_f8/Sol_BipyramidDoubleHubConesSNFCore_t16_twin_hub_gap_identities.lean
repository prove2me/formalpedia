-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t16_twin_hub_gap_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:34:44.9652+00:00
-- url     : https://prove2.me/submissions/ed2c4af4-9a41-4032-8304-aaafcf5b7969

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution (n : Nat) (hn : n >= 4) :
    4 * (n - 4) + 16 = 4 * n := by omega
