-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.sqrt_balance_and_guesses
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:15:06.961672+00:00
-- url     : https://prove2.me/submissions/88d9f2d1-daac-4314-88a2-c980336e56ed

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    -- with d₀ = ⌈√n⌉ the two stages of Eq. (6) balance: n/d₀ + d₀ ≤ 3√n
    (n : ℝ) / ⌈Real.sqrt n⌉₊ + ⌈Real.sqrt n⌉₊ ≤ 3 * Real.sqrt n ∧
    -- the dyadic guesses L = 1, 2, 4, ... up to the first power ≥ C number ⌈log₂ C⌉ + 1
    (∀ C : ℕ, 1 ≤ C → C ≤ 2 ^ Nat.clog 2 C ∧ (Nat.clog 2 C = 0 ∨ 2 ^ (Nat.clog 2 C - 1) < C)) := by
  constructor
  · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hnR
    have hceil_ge : Real.sqrt n ≤ ⌈Real.sqrt n⌉₊ := Nat.le_ceil _
    have hceil_lt : (⌈Real.sqrt n⌉₊ : ℝ) < Real.sqrt n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hpos : (0 : ℝ) < ⌈Real.sqrt n⌉₊ := by linarith
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
    have h1 : (n : ℝ) / ⌈Real.sqrt n⌉₊ ≤ Real.sqrt n := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  · intro C hC
    refine ⟨Nat.le_pow_clog (by norm_num) C, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.clog 2 C) with h | h
    · left; exact h
    · right
      have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := C)
      apply this
      by_contra hle
      push Not at hle
      have : C = 1 := by omega
      subst this
      simp at h
