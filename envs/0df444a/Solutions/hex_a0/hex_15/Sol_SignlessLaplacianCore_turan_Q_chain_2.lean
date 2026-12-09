-- Prove2me | solution 1 for SignlessLaplacianCore.turan_Q_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:17:39.934382+00:00
-- url     : https://prove2.me/submissions/ae7e2e1c-f63c-4545-ac07-f5ae4ec93dbc

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (n m : Nat) :
    (n - 1) * m ∣ (n - 1) * (m * m) := by
  exact Nat.mul_dvd_mul_left (n - 1) (Nat.dvd_mul_right m m)
