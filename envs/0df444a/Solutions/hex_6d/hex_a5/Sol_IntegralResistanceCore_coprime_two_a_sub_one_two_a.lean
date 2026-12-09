-- Prove2me | solution 1 for IntegralResistanceCore.coprime_two_a_sub_one_two_a
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:13:17.705755+00:00
-- url     : https://prove2.me/submissions/5e635ff1-8ab9-4406-8130-88f8875fc79d

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (a : Nat) (ha : 1 ≤ a) :
    Nat.Coprime (2 * a - 1) (2 * a) := by
  have h : 2 * a = (2 * a - 1) + 1 := by omega
  rw [h]
  show Nat.gcd (2 * a - 1) ((2 * a - 1) + 1) = 1
  rw [Nat.add_comm (2 * a - 1) 1, Nat.gcd_add_self_right, Nat.gcd_one_right]
