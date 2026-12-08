-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t14_lambda_six_tq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:18:11.724316+00:00
-- url     : https://prove2.me/submissions/1262b701-11b2-4c4d-81b8-adf2ec222939

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution (t : Nat) :
    6 * t + 12 = 6 * (t + 2) := by omega
