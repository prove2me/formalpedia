-- Prove2me | solution 2 for IntegralResistanceCore.twelve_dvd_mult4_cube_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:13:50.197571+00:00
-- url     : https://prove2.me/submissions/15afaf2a-676a-4032-b803-951e89a32373

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF
import Theorems.hex_ac.hex_2a.Thm_IntegralResistanceCore_three_dvd_cube_sub_self

open IntegralResistanceCore

theorem solution (k : Nat) (hk : 1 ≤ k) :
    12 ∣ (4 * k) * ((4 * k) * (4 * k) - 1) := by
  have h3 : 3 ∣ (4 * k) * ((4 * k) * (4 * k) - 1) :=
    three_dvd_cube_sub_self (4 * k) (by omega)
  have h4 : 4 ∣ (4 * k) * ((4 * k) * (4 * k) - 1) :=
    Nat.dvd_trans (Nat.dvd_mul_right 4 k) (Nat.dvd_mul_right (4 * k) _)
  have hcop : Nat.Coprime 3 4 := by decide
  exact hcop.mul_dvd_of_dvd_of_dvd h3 h4
