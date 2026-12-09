-- Prove2me | solution 2 for SignlessLaplacianCore.wheel_Q_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:20:10.738373+00:00
-- url     : https://prove2.me/submissions/bdc4a7a5-71f8-4280-b53e-f53ae0c5f615

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (n : Nat) :
    Nat.gcd (4 * n) (fib n) ∣ fib n :=
  Nat.gcd_dvd_right (4 * n) (fib n)
