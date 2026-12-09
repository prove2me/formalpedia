-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t10_paley_sym_design_params
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:48:27.088098+00:00
-- url     : https://prove2.me/submissions/14096cce-2c19-4dc4-94a8-5022c33d8238

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution :
    (11 - 1) * 1 / 4 * 0 + 11 = 11 ∧
    5 - 2 = 3 ∧ 9 - 4 = 5 ∧ 11 - 5 = 6 ∧
    2 * 11 = 22 ∧ 2 * 19 = 38 ∧ 2 * 23 = 46 := by decide
