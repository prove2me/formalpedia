-- Prove2me | solution 1 for WoodallGCD.sturmian_eval_at_top_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:53:16.278458+00:00
-- url     : https://prove2.me/submissions/df6d4e4f-4e6e-4db0-8a93-8c9939980caf

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution :
    1 - minFSturm 4 3 = phiZChain 4 3 ∧
    1 - minFSturm 5 2 = phiZChain 5 2 ∧
    1 - minFSturm 5 3 = phiZChain 5 3 ∧
    1 - minFSturm 6 2 = phiZChain 6 2 ∧
    1 - minFSturm 6 3 = phiZChain 6 3 ∧
    1 - minFSturm 7 2 = phiZChain 7 2 := by decide
