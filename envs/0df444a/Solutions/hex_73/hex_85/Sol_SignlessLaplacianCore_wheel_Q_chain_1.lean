-- Prove2me | solution 1 for SignlessLaplacianCore.wheel_Q_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:18:45.407937+00:00
-- url     : https://prove2.me/submissions/611afe1c-3487-4338-bb5e-e398182dd023

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (n : Nat) :
    Nat.gcd (4 * n) (fib n) ∣ fib n := by
  exact Nat.gcd_dvd_right _ _
