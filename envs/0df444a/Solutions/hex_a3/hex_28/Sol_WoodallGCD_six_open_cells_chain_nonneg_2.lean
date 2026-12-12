-- Prove2me | solution 2 for WoodallGCD.six_open_cells_chain_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:55:27.016114+00:00
-- url     : https://prove2.me/submissions/7cb6a6fa-88ac-45b7-a7d4-5497e4a08f09

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution :
    phiZChain 3 2 = 1 ∧ phiZChain 3 3 = 0 ∧ phiZChain 3 4 = 0 ∧
    phiZChain 4 2 = 0 ∧ phiZChain 4 3 = 0 ∧ phiZChain 5 2 = 0 := by
  decide
