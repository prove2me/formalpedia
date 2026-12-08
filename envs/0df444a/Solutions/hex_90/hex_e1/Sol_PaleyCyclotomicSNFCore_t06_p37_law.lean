-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t06_p37_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:40:09.628271+00:00
-- url     : https://prove2.me/submissions/3984d45d-e7d7-4d1d-89fb-1ccd44343d81

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution : 19 + 17 + 1 = 37 ∧ paleyTq 37 = 7 ∧ paleyPer 37 = 54 := by decide
