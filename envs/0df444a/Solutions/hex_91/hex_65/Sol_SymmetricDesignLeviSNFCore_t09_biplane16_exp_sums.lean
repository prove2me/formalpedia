-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t09_biplane16_exp_sums
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:48:10.536892+00:00
-- url     : https://prove2.me/submissions/7ba20b56-389f-43f4-89fb-2a3ef2f6f8e6

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution :
    12 + 8 + 10 + 2 = 32 ∧
    16 + 14 + 2 = 32 ∧
    12 + 4 + 1 + 4 + 9 + 1 + 1 = 32 ∧
    16 + 1 + 13 + 1 + 1 = 32 ∧
    2 + 13 + 15 + 1 + 1 = 32 := by decide
