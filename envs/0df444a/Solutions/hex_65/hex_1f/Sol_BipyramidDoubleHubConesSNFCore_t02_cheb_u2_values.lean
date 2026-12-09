-- Prove2me | solution 1 for BipyramidDoubleHubConesSNFCore.t02_cheb_u2_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:30:54.957681+00:00
-- url     : https://prove2.me/submissions/c7ac3e36-7efc-4817-b205-6b2bfcac74a7

import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore

theorem solution :
    chebU2 2 = 4 ∧ chebU2 3 = 15 ∧ chebU2 4 = 56 ∧ chebU2 5 = 209 ∧
    chebU2 6 = 780 ∧ chebU2 7 = 2911 ∧ chebU2 8 = 10864 ∧ chebU2 9 = 40545 := by decide
