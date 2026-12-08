-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t08_p49_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:40:57.938476+00:00
-- url     : https://prove2.me/submissions/d1fd9d52-e6ae-4b2e-bb04-68ded8a2a5f6

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution : 24 + 1 + 23 + 1 = 49 ∧ paleyTq 49 = 10 ∧ paleyPer 49 = 72 := by decide
