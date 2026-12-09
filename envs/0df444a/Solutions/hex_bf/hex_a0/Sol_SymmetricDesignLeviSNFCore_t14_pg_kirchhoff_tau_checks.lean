-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t14_pg_kirchhoff_tau_checks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:49:33.035535+00:00
-- url     : https://prove2.me/submissions/b1e2b3f9-22c4-4934-9363-ba67470c46c8

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution :
    7 * 3 = 21 ∧ 13 * 4 = 52 ∧ 21 * 5 = 105 ∧ 31 * 6 = 186 ∧ 57 * 8 = 456 := by decide
