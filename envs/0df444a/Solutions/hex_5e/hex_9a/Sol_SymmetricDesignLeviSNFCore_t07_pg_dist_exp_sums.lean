-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t07_pg_dist_exp_sums
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:47:43.046629+00:00
-- url     : https://prove2.me/submissions/c3101ab8-7bef-4f3a-8802-7b705052ad04

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution :
    2 + 10 + 1 + 1 = 14 ∧
    2 + 12 + 11 + 1 = 26 ∧
    2 + 19 + 20 + 1 = 42 ∧
    2 + 30 + 28 + 1 + 1 = 62 := by decide
