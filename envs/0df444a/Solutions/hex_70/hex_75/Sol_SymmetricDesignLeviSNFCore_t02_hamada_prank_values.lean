-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t02_hamada_prank_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:46:20.292165+00:00
-- url     : https://prove2.me/submissions/fa5c78ce-a622-4b91-9944-fdc23da31478

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution :
    pgHamadaPrime 2 = 4 ∧
    pgHamadaPrime 3 = 7 ∧
    3 * 3 + 1 = 10 ∧
    pgHamadaPrime 5 = 16 ∧
    pgHamadaPrime 7 = 29 := by decide
