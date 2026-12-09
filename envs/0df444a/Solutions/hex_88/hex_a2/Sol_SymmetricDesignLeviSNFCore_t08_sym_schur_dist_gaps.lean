-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t08_sym_schur_dist_gaps
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:47:59.467537+00:00
-- url     : https://prove2.me/submissions/6c1874f2-7d5d-47db-a64e-d42a42f00e30

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution :
    2 * (2 - 1) = 2 ∧
    2 * (3 - 1) = 4 ∧
    2 * (4 - 1) = 6 ∧
    2 * (5 - 1) = 8 ∧
    2 * (7 - 1) = 12 := by decide
