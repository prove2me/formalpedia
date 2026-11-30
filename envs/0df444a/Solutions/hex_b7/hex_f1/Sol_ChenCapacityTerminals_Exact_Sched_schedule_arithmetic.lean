-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.schedule_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:31:08.444334+00:00
-- url     : https://prove2.me/submissions/401bf826-3873-448a-a634-336bb4e05ef8

import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (lam T d n : ℕ) (M : ℝ) (hlam : 1 ≤ lam) (hT : lam ≤ T) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hM : 0 ≤ M) :
    (∃ i : ℕ, 2 ^ i ≤ lam ∧ lam < 2 ^ (i + 1) ∧ i ≤ Nat.log 2 T) ∧
    (d : ℝ) / 3 ≤ (max 1 (d / 2) : ℕ) ∧
    M + M / n * (d : ℝ) ^ 2 * ((n : ℝ) / (max 1 (d / 2) : ℕ)) ≤ 4 * M * d := by
  refine ⟨⟨Nat.log 2 lam, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) lam,
    Nat.log_mono_right hT⟩, ?_⟩
  set g := max 1 (d / 2) with hg
  have hg3 : d ≤ 3 * g := by
    have : d ≤ 3 * (d / 2) ∨ d = 2 := by omega
    rcases this with h | h
    · exact h.trans (by have := le_max_right 1 (d / 2); omega)
    · subst h; have := le_max_left 1 (2 / 2); omega
  have hg1 : 1 ≤ g := le_max_left _ _
  have hgR : (0:ℝ) < g := by exact_mod_cast hg1
  have hg3R : (d : ℝ) ≤ 3 * g := by exact_mod_cast hg3
  have p2 : (d : ℝ) / 3 ≤ g := by linarith
  refine ⟨p2, ?_⟩
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have heq : M / n * (d : ℝ) ^ 2 * ((n : ℝ) / g) = M * d * (d / g) := by
    field_simp
  rw [heq]
  have hdg : (d : ℝ) / g ≤ 3 := by rw [div_le_iff₀ hgR]; linarith
  have h1 : M * d * (d / g) ≤ M * d * 3 := mul_le_mul_of_nonneg_left hdg (by positivity)
  have h2 : M ≤ M * d := by nlinarith
  linarith
