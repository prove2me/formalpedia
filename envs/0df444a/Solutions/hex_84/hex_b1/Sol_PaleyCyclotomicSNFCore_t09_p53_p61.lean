-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t09_p53_p61
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:48:08.901059+00:00
-- url     : https://prove2.me/submissions/5994a825-409f-4bef-a502-9f195c6a7aac

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution : paleyTq 53 = 11 ∧ paleyPer 53 = 78 ∧ paleyTq 61 = 13 ∧ paleyPer 61 = 90 := by decide
