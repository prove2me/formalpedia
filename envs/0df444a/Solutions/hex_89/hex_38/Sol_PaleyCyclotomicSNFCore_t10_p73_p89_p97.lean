-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t10_p73_p89_p97
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:15:31.917878+00:00
-- url     : https://prove2.me/submissions/f750eb19-3024-4e03-ad97-b6a223abb1dd

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution : paleyTq 73 = 16 ∧ paleyTq 89 = 20 ∧ paleyTq 97 = 22 := by decide
