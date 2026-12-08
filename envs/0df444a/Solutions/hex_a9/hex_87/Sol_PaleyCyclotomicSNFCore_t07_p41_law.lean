-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t07_p41_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:40:29.777955+00:00
-- url     : https://prove2.me/submissions/6a1c081c-bf46-43b2-8cdd-e521acd4ff8e

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution : 20 + 1 + 19 + 1 = 41 ∧ paleyTq 41 = 8 ∧ paleyPer 41 = 60 := by decide
