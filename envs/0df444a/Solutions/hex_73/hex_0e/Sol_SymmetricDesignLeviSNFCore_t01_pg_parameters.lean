-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t01_pg_parameters
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:46:03.844807+00:00
-- url     : https://prove2.me/submissions/dee92722-678d-411a-aa53-838ebf85856f

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution :
    pgOrder 2 = 7 ∧ pgDeg 2 = 3 ∧
    pgOrder 3 = 13 ∧ pgDeg 3 = 4 ∧
    pgOrder 4 = 21 ∧ pgDeg 4 = 5 ∧
    pgOrder 5 = 31 ∧ pgDeg 5 = 6 ∧
    pgOrder 7 = 57 ∧ pgDeg 7 = 8 := by decide
