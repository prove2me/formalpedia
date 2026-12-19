-- Prove2me | solution 1 for mse_5011086
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:39:59.090714+00:00
-- url     : https://prove2.me/submissions/0ab97238-335d-4afd-a807-4e1fa2fbf1d3

import Mathlib
set_option autoImplicit false

namespace Mse5011086

theorem dvd3 (j : ℕ) : 3 ∣ 4^j - 1 := by
  have := Nat.sub_dvd_pow_sub_pow 4 1 j
  simpa using this

theorem main : ∀ n : ℕ, 1 < n →
    ((∃ k : ℕ, 3*n + 1 = 2^k) ↔
    (∃ j : ℕ, 1 < j ∧ n = (4^j - 1) / 3)) := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · refine ⟨j, ?_, ?_⟩
      · by_contra h
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> simp at hk <;> omega
      · have h4 : (4:ℕ)^j = 2^(2*j) := by rw [pow_mul]; norm_num
        omega
    · exfalso
      have h : (2:ℕ)^(2*j+1) % 3 = 2 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2*j, ?_⟩
    have h := dvd3 j
    have h4 : (4:ℕ)^j = 2^(2*j) := by rw [pow_mul]; norm_num
    have hp : 0 < 4^j := by positivity
    omega

end Mse5011086

theorem solution : ∀ n : ℕ, 1 < n →
    ((∃ k : ℕ, 3*n + 1 = 2^k) ↔
    (∃ j : ℕ, 1 < j ∧ n = (4^j - 1) / 3)) := Mse5011086.main
