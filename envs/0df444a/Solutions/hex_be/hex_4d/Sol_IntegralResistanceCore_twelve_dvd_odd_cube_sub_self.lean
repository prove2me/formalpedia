-- Prove2me | solution 1 for IntegralResistanceCore.twelve_dvd_odd_cube_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:13:33.753809+00:00
-- url     : https://prove2.me/submissions/83ca4371-3988-4a18-b0f6-9ebbc5a2573c

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF
import Theorems.hex_ac.hex_2a.Thm_IntegralResistanceCore_three_dvd_cube_sub_self

open IntegralResistanceCore

theorem solution (k : Nat) :
    12 ∣ (2 * k + 1) * ((2 * k + 1) * (2 * k + 1) - 1) := by
  have h3 : 3 ∣ (2 * k + 1) * ((2 * k + 1) * (2 * k + 1) - 1) :=
    three_dvd_cube_sub_self (2 * k + 1) (by omega)
  have h4 : 4 ∣ (2 * k + 1) * ((2 * k + 1) * (2 * k + 1) - 1) := by
    have h4k : (2 * k) * (2 * k) = 4 * (k * k) := by
      calc
        (2 * k) * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k (2 * k)
        _ = 2 * ((2 * k) * k) := by rw [Nat.mul_comm k (2 * k)]
        _ = 2 * (2 * (k * k)) := by rw [Nat.mul_assoc 2 k k]
        _ = (2 * 2) * (k * k) := (Nat.mul_assoc 2 2 (k * k)).symm
    have hsq : (2 * k + 1) * (2 * k + 1) - 1 = 4 * (k * k + k) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      rw [h4k]
      omega
    rw [hsq]
    exact Nat.dvd_trans (Nat.dvd_mul_right 4 (k * k + k)) (Nat.dvd_mul_left _ (2 * k + 1))
  have hcop : Nat.Coprime 3 4 := by decide
  exact hcop.mul_dvd_of_dvd_of_dvd h3 h4
