-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_doubling_search_index_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:35.19307+00:00
-- url     : https://prove2.me/submissions/6ed96ffc-b52f-401c-9538-99770a5fc26a

import Mathlib

theorem solution (p : ℕ → Prop) (hp : ∀ a b : ℕ, a ≤ b → p a → p b) (k : ℕ)
    (hpk : p k) (hmin : ∀ j : ℕ, j < k → ¬ p j) :
    ∃ n : ℕ, p (2 ^ n) ∧ (∀ j : ℕ, j < n → ¬ p (2 ^ j)) ∧ (n = 0 ∨ 2 ^ (n - 1) < k) ∧
      k ≤ 2 ^ n ∧ n ≤ Nat.log 2 k + 1 ∧ n + (n - 1) ≤ 2 * Nat.log 2 k + 1 := by
  have hc : Nat.clog 2 k ≤ Nat.log 2 k + 1 := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact (Nat.lt_pow_succ_log_self (by norm_num) k).le
  refine ⟨Nat.clog 2 k, ?_, ?_, ?_, ?_, hc, by omega⟩
  · exact hp _ _ (Nat.le_pow_clog (by norm_num) k) hpk
  · intro j hj hpj
    have hlt : 2 ^ j < k := by
      by_contra hc
      rw [not_lt, ← Nat.clog_le_iff_le_pow (by norm_num)] at hc
      omega
    exact hmin _ hlt hpj
  · rcases Nat.eq_zero_or_pos (Nat.clog 2 k) with h | h
    · exact Or.inl h
    · right
      by_contra hc
      rw [not_lt, ← Nat.clog_le_iff_le_pow (by norm_num)] at hc
      omega
  · exact Nat.le_pow_clog (by norm_num) k
