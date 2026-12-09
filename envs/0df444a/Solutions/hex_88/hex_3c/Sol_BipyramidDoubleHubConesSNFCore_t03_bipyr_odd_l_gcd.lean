-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t03_bipyr_odd_l_gcd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:31:11.661654+00:00
-- url     : https://prove2.me/submissions/50e202d5-32a2-4d42-bd18-134b5ea6f8e0

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution :
    Nat.gcd 5 (chebR 2) = 1 ∧
    Nat.gcd 15 (chebR 7) = 5 ∧
    Nat.gcd 17 (chebR 7) = 1 := by decide
