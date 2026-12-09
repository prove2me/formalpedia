-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t02_luc_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:28:15.986702+00:00
-- url     : https://prove2.me/submissions/339776e0-2391-4c9e-bcc2-fb8587c66aec

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution :
    luc 5 = 11 ∧ luc 7 = 29 ∧ luc 9 = 76 ∧ luc 11 = 199 ∧ luc 13 = 521 := by decide
