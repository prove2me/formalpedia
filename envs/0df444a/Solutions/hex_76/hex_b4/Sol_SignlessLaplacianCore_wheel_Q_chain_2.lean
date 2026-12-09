-- Prove2me | solution 1 for SignlessLaplacianCore.wheel_Q_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:18:43.016901+00:00
-- url     : https://prove2.me/submissions/6b423481-2938-46a0-b330-0ce4e2953ab8

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (n : Nat) :
    fib n ∣ (4 * n * fib n) / Nat.gcd (4 * n) (fib n) := by
  rw [Nat.mul_comm (4 * n) (fib n), Nat.mul_div_assoc (fib n) (Nat.gcd_dvd_left _ _)]
  exact Nat.dvd_mul_right _ _
