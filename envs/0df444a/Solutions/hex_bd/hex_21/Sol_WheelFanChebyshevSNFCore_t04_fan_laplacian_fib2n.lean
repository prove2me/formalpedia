-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t04_fan_laplacian_fib2n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:28:44.132477+00:00
-- url     : https://prove2.me/submissions/02fce15f-8b63-4925-8dc7-3ff84fd3f7f1

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution :
    fib 8 = 21 ∧ fib 10 = 55 ∧ fib 12 = 144 ∧ fib 14 = 377 ∧ fib 16 = 987 := by decide
