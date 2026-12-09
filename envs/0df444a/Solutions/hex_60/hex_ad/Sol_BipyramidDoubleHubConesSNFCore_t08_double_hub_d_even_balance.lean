-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t08_double_hub_d_even_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:32:36.171168+00:00
-- url     : https://prove2.me/submissions/56794528-8dd8-4d40-a73b-deb12f2e643f

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution (n : Nat) :
    n + 1 + 1 = n + 2 := by omega
