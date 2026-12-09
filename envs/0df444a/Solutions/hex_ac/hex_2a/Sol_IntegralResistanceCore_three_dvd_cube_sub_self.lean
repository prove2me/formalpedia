-- Prove2me | solution 1 for IntegralResistanceCore.three_dvd_cube_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:12:20.530968+00:00
-- url     : https://prove2.me/submissions/406f9a5f-abc0-467c-8c84-604048b7df01

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (N : Nat) (hN : 1 ≤ N) :
    3 ∣ N * (N * N - 1) := by
  obtain ⟨k, h | h | h⟩ : ∃ k, N = 3 * k ∨ N = 3 * k + 1 ∨ N = 3 * k + 2 := ⟨N / 3, by omega⟩
  · subst h
    exact ⟨k * (3 * k * (3 * k) - 1), by rw [Nat.mul_assoc]⟩
  · subst h
    have e : (3 * k + 1) * (3 * k + 1) - 1 = 3 * (k * (3 * k + 2)) := by
      apply Nat.sub_eq_of_eq_add
      grind
    rw [e]
    exact ⟨(3 * k + 1) * (k * (3 * k + 2)), by grind⟩
  · subst h
    have e : (3 * k + 2) * (3 * k + 2) - 1 = 3 * ((k + 1) * (3 * k + 1)) := by
      apply Nat.sub_eq_of_eq_add
      grind
    rw [e]
    exact ⟨(3 * k + 2) * ((k + 1) * (3 * k + 1)), by grind⟩
