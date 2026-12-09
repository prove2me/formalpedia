-- Prove2me | solution 2 for SignlessLaplacianCore.wheel_Q_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:20:27.20322+00:00
-- url     : https://prove2.me/submissions/911ec22f-d328-4bcc-82a1-59f2f2be3c2f

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (n : Nat) :
    fib n ∣ (4 * n * fib n) / Nat.gcd (4 * n) (fib n) := by
  have hd : Nat.gcd (4 * n) (fib n) ∣ 4 * n := Nat.gcd_dvd_left (4 * n) (fib n)
  have hrew : (4 * n * fib n) / Nat.gcd (4 * n) (fib n)
      = ((4 * n) / Nat.gcd (4 * n) (fib n)) * fib n := by
    rw [Nat.mul_comm (4 * n) (fib n), Nat.mul_div_assoc (fib n) hd, Nat.mul_comm]
  rw [hrew]
  exact Nat.dvd_mul_left (fib n) _
