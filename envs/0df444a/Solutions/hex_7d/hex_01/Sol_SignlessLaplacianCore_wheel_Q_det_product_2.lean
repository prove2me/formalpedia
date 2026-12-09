-- Prove2me | solution 2 for SignlessLaplacianCore.wheel_Q_det_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:20:38.565027+00:00
-- url     : https://prove2.me/submissions/29482592-ea04-4d25-b7b4-4b53d0c81d88

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (n : Nat) :
    Nat.gcd (4 * n) (fib n) * ((4 * n * fib n) / Nat.gcd (4 * n) (fib n)) = 4 * n * fib n := by
  have hd : Nat.gcd (4 * n) (fib n) ∣ 4 * n * fib n :=
    Nat.dvd_trans (Nat.gcd_dvd_left (4 * n) (fib n)) (Nat.dvd_mul_right (4 * n) (fib n))
  exact Nat.mul_div_cancel' hd
