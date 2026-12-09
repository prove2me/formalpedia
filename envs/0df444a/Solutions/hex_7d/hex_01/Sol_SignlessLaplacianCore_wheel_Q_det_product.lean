-- Prove2me | solution 1 for SignlessLaplacianCore.wheel_Q_det_product
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:18:40.750234+00:00
-- url     : https://prove2.me/submissions/f7296b27-ba67-4c0d-9005-eb5186caed26

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (n : Nat) :
    Nat.gcd (4 * n) (fib n) * ((4 * n * fib n) / Nat.gcd (4 * n) (fib n)) = 4 * n * fib n := by
  exact Nat.mul_div_cancel' (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ _))
