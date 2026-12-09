-- Prove2me | solution 2 for IntegralResistanceCore.coprime_two_a_sub_one_two_a
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:15:08.077172+00:00
-- url     : https://prove2.me/submissions/8f2e1988-e6ce-42e1-88dc-4adfcf5459a4

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem solution (a : Nat) (ha : 1 ≤ a) :
    Nat.Coprime (2 * a - 1) (2 * a) := by
  rcases a with _ | a'; · omega
  have h1 : 2 * (a' + 1) - 1 = 2 * a' + 1 := by omega
  have h2 : 2 * (a' + 1) = 1 + (2 * a' + 1) := by omega
  rw [h1, h2, Nat.Coprime, Nat.gcd_add_self_right]
  exact Nat.gcd_one_right (2 * a' + 1)
