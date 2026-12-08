-- Prove2me | solution 1 for SeidelMatrixCore.wheel_seidel_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:14:28.753853+00:00
-- url     : https://prove2.me/submissions/54e75628-3c9c-45a7-bf08-07c3777458ae

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (n y : Nat) :
    Nat.gcd n y ∣ y :=
  Nat.gcd_dvd_right n y
