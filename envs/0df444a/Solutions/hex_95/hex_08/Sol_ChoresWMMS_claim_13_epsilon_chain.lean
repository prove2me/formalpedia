-- Prove2me | solution 1 for ChoresWMMS.claim_13_epsilon_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:31:01.331356+00:00
-- url     : https://prove2.me/submissions/d66353f3-d993-49d3-9014-c59e192bc026

import Mathlib

theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k) :
    5 ≤ k ∧ (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k ∧
    (4 / (2 : ℝ) ^ k ≤ 4 / (k : ℝ) ^ 2 ∧ 4 / (k : ℝ) ^ 2 < ε ^ 4 / 4 ∧ ε ^ 4 / 4 < ε) ∧
    (1 / (3 * (2 : ℝ) ^ k) ≤ 1 / (3 * (k : ℝ) ^ 2) ∧ 1 / (3 * (k : ℝ) ^ 2) < ε ^ 4 / 48 ∧
      ε ^ 4 / 48 < ε) ∧
    2 - ε < 3 / 2 - 1 / (3 * (2 : ℝ) ^ k) + 1 / 2 := by
  have he2 : 0 < ε ^ 2 := by positivity
  have he21 : ε ^ 2 < 1 := by nlinarith
  have h4 : 4 < 4 / ε ^ 2 := by rw [lt_div_iff₀ he2]; nlinarith
  have hkR : (4 : ℝ) < k := lt_trans h4 hk
  have hk5 : 5 ≤ k := by
    have : (4 : ℕ) < k := by exact_mod_cast hkR
    omega
  have hkpos : (0 : ℝ) < k := by linarith
  -- k^2 ≤ 2^k in ℕ
  have hpowN : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ 2 n]
      have : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      omega
  have hpow : (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by exact_mod_cast hpowN k (by omega)
  have hk2pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hekey : 4 < ε ^ 2 * k := by rw [div_lt_iff₀ he2] at hk; linarith
  have h16 : 16 < ε ^ 4 * (k : ℝ) ^ 2 := by nlinarith
  have he4 : 0 < ε ^ 4 := by positivity
  have he4lt : ε ^ 4 < ε := by
    have : ε ^ 3 < 1 := by nlinarith [pow_pos hε0 3]
    nlinarith
  have hA : 4 / (2 : ℝ) ^ k ≤ 4 / (k : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) hk2pos hpow
  have hB : 4 / (k : ℝ) ^ 2 < ε ^ 4 / 4 := by
    rw [div_lt_div_iff₀ hk2pos (by norm_num)]; nlinarith
  have hC : 1 / (3 * (2 : ℝ) ^ k) ≤ 1 / (3 * (k : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hD : 1 / (3 * (k : ℝ) ^ 2) < ε ^ 4 / 48 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨hk5, hpow, ⟨hA, hB, by linarith⟩, ⟨hC, hD, by linarith⟩, ?_⟩
  linarith
