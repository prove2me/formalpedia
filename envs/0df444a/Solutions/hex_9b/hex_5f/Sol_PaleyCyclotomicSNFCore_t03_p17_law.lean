-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t03_p17_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:39:19.607393+00:00
-- url     : https://prove2.me/submissions/4346be85-dc36-48b7-9dc1-b0f74ead7764

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution : 8 + 8 + 1 = 17 ∧ paleyTq 17 = 2 ∧ paleyPer 17 = 24 := by decide
