-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t14_double_hub_adj_4m_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:34:16.747108+00:00
-- url     : https://prove2.me/submissions/3be6792b-e79c-4752-9890-06b0ddc6b90f

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution (n : Nat) (hn : n >= 1) :
    (n - 1) + 1 + 2 = n + 2 := by omega
