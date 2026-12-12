-- Prove2me | solution 1 for WoodallGCD.six_open_cells_chain_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:53:44.016982+00:00
-- url     : https://prove2.me/submissions/18358fad-54e7-4883-9b90-42823a3ba4ef

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution :
    phiZChain 3 2 = 1 ∧ phiZChain 3 3 = 0 ∧ phiZChain 3 4 = 0 ∧
    phiZChain 4 2 = 0 ∧ phiZChain 4 3 = 0 ∧ phiZChain 5 2 = 0 := by decide
