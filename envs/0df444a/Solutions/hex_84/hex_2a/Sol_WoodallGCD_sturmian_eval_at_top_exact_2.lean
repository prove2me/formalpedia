-- Prove2me | solution 2 for WoodallGCD.sturmian_eval_at_top_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:55:53.544706+00:00
-- url     : https://prove2.me/submissions/367d9cab-83a8-4226-99e8-a4fa9207cdcd

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution :
    1 - minFSturm 4 3 = phiZChain 4 3 ∧
    1 - minFSturm 5 2 = phiZChain 5 2 ∧
    1 - minFSturm 5 3 = phiZChain 5 3 ∧
    1 - minFSturm 6 2 = phiZChain 6 2 ∧
    1 - minFSturm 6 3 = phiZChain 6 3 ∧
    1 - minFSturm 7 2 = phiZChain 7 2 := by
  decide
