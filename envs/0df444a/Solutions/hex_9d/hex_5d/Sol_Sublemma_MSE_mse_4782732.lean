-- Prove2me | solution 1 for Sublemma.MSE.mse_4782732
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:56:52.495238+00:00
-- url     : https://prove2.me/submissions/2d9c31c3-d631-4b65-8221-c4242e11b9a2

import Mathlib

set_option autoImplicit false

theorem solution : ∀ (n : ℕ) (hlo : 7 ≤ n) (hhi : n ≤ 99) (hn : n % 2 = 1),
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = 3 + p + q := by
  intro n hlo hhi hn
  interval_cases n
  · exact ⟨2, 2, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 3, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 5, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 7, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 7, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 11, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 13, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 13, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 17, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 19, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 19, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 23, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 23, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 23, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 29, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 31, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 31, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 31, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 37, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 37, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 41, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 43, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 43, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 47, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 47, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 47, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 53, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 53, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 53, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 59, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 61, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 61, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 61, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 67, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 67, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 71, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 73, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 73, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 73, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 79, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 79, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 83, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 83, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 83, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨3, 89, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨5, 89, by norm_num, by norm_num, rfl⟩
  · omega
  · exact ⟨7, 89, by norm_num, by norm_num, rfl⟩
