-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t06_wheel_q_det_products
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:29:17.889127+00:00
-- url     : https://prove2.me/submissions/ed7c719f-5af5-450b-9535-c8febae1dfdb

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution :
    3 * 48 = 4 * 4 * fib 4 ^ 2 ∧
    5 * 5 * 20 = 4 * 5 * fib 5 ^ 2 ∧
    8 * 8 * 24 = 4 * 6 * fib 6 ^ 2 ∧
    2 * 34 * 612 = 4 * 9 * fib 9 ^ 2 ∧
    48 * 144 * 144 = 4 * 12 * fib 12 ^ 2 := by decide
