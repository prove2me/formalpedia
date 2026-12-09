-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t06_odd_l_exp_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:32:02.242558+00:00
-- url     : https://prove2.me/submissions/3889a255-c2a6-45eb-9f7b-1f8bd7b600e4

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution (n : Nat) (hn : n >= 2) :
    (n - 2) + 1 + 1 + 1 + 1 = n + 2 := by omega
