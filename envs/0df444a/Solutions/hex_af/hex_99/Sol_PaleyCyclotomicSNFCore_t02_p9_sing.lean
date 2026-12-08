-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t02_p9_sing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:39:03.160287+00:00
-- url     : https://prove2.me/submissions/7c3c9bf7-d050-4ab6-9703-5cb2fcb4443e

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution : 4 + 1 + 4 = 9 ∧ paleyPer 9 = 12 := by decide
