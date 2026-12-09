-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t07_double_hub_d_odd_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:32:19.482255+00:00
-- url     : https://prove2.me/submissions/999a0df9-5bf0-4296-9914-c6dfbfd4e271

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution (n : Nat) :
    (n + 1) + 1 = n + 2 := by omega
