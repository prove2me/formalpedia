-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t05_wheel_q_gcds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:29:01.240194+00:00
-- url     : https://prove2.me/submissions/3ba38be4-4cb7-4234-893e-2491722eede4

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution :
    Nat.gcd (4 * 4) (fib 4) = 1 ∧
    Nat.gcd (4 * 5) (fib 5) = 5 ∧
    Nat.gcd (4 * 6) (fib 6) = 8 ∧
    Nat.gcd (4 * 9) (fib 9) = 2 ∧
    Nat.gcd (4 * 10) (fib 10) = 5 ∧
    Nat.gcd (4 * 12) (fib 12) = 48 := by decide
