-- Prove2me | solution 2 for IntegralResistanceCore.six_dvd_even_cube_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:14:06.747104+00:00
-- url     : https://prove2.me/submissions/6a623153-30b8-4ac1-8015-2c543a846710

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF
import Theorems.hex_ac.hex_2a.Thm_IntegralResistanceCore_three_dvd_cube_sub_self

open IntegralResistanceCore

theorem solution (k : Nat) (hk : 1 ≤ k) :
    6 ∣ (2 * k) * ((2 * k) * (2 * k) - 1) := by
  have h3 : 3 ∣ (2 * k) * ((2 * k) * (2 * k) - 1) :=
    three_dvd_cube_sub_self (2 * k) (by omega)
  have h2 : 2 ∣ (2 * k) * ((2 * k) * (2 * k) - 1) :=
    Nat.dvd_trans (Nat.dvd_mul_right 2 k) (Nat.dvd_mul_right (2 * k) _)
  have hcop : Nat.Coprime 2 3 := by decide
  exact hcop.mul_dvd_of_dvd_of_dvd h2 h3
