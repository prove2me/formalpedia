-- Prove2me | solution 1 for SeidelMatrixCore.wheel_seidel_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:14:48.743914+00:00
-- url     : https://prove2.me/submissions/d08c3f57-08e5-4ccc-81fa-b58671d50a13

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (n y c : Nat) :
    y ∣ (c * n * y) / Nat.gcd n y := by
  have hd : Nat.gcd n y ∣ c * n := Nat.dvd_trans (Nat.gcd_dvd_left n y) (Nat.dvd_mul_left n c)
  have hrew : (c * n * y) / Nat.gcd n y = ((c * n) / Nat.gcd n y) * y := by
    rw [Nat.mul_comm (c * n) y, Nat.mul_div_assoc y hd, Nat.mul_comm]
  rw [hrew]
  exact Nat.dvd_mul_left y _
