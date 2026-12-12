-- Prove2me | solution 1 for ShiftedSemigroupCore.wilf_m3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:06:26.768233+00:00
-- url     : https://prove2.me/submissions/7e965327-ff1f-4033-9d05-39b4b055195b

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
import Theorems.hex_e8.hex_75.Thm_ShiftedSemigroupCore_pow_sub_one_bernoulli

open ShiftedSemigroupCore

theorem solution (d : Nat) (hd : 3 ≤ d) :
    4 * d ^ 5 ≤ 8 * (4 * (d - 1) * d ^ 3 + (d - 1) ^ 5) := by
  by_cases hsmall : d ≤ 9
  · have hcases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hbern := pow_sub_one_bernoulli d (by omega) 5 (by omega)
    have h10 : 10 * d ^ 4 ≤ d ^ 5 := by
      have hd10 : 10 ≤ d := by omega
      have hmul := Nat.mul_le_mul_right (d ^ 4) hd10
      have hp : d * d ^ 4 = d ^ 5 := by rw [Nat.mul_comm]; rfl
      omega
    have hsub : 5 - 1 = 4 := rfl
    rw [hsub] at hbern
    omega
