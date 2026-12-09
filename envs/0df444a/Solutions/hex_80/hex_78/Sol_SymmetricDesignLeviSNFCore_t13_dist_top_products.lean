-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t13_dist_top_products
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:49:16.443465+00:00
-- url     : https://prove2.me/submissions/88be64a2-7807-4b50-b41d-549f0885a142

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution :
    4 * 385 = 1540 ∧
    6 * 403 = 2418 ∧
    8 * 987 = 7896 ∧
    24 * 329 = 7896 := by decide
