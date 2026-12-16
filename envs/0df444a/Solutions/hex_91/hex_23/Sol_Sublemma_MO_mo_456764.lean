-- Prove2me | solution 1 for Sublemma.MO.mo_456764
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:52:33.396376+00:00
-- url     : https://prove2.me/submissions/854c00ef-a4b0-417f-8397-1084ac1c947c

import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ a : ℤ, ∃ m : ℤ,
    (a : ℚ) ^ (k + 1) * ((a : ℚ) ^ (2 * k) - 1) * (bernoulli (2 * k) : ℚ) / (2 * k : ℚ) = m := by
  intro k h1 h2 a
  have k12 : ∀ x : ZMod 12, x ^ 2 * (x ^ 2 - 1) = 0 := by decide +kernel
  have k120 : ∀ x : ZMod 120, x ^ 3 * (x ^ 4 - 1) = 0 := by decide +kernel
  have e2 : bernoulli 2 = 1 / 6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]
  have e4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  interval_cases k
  · have hz : ((a ^ 2 * (a ^ 2 - 1) : ℤ) : ZMod 12) = 0 := by
      push_cast
      exact k12 _
    have hd : ((12 : ℕ) : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp hz
    obtain ⟨m, hm⟩ := hd
    refine ⟨m, ?_⟩
    have hq : (a : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 1) = 12 * m := by
      have h := congrArg (Int.cast : ℤ → ℚ) hm
      push_cast at h
      linarith
    simp only [show 2 * 1 = 2 from rfl, show 1 + 1 = 2 from rfl, e2, Nat.cast_one]
    linarith
  · have hz : ((a ^ 3 * (a ^ 4 - 1) : ℤ) : ZMod 120) = 0 := by
      push_cast
      exact k120 _
    have hd : ((120 : ℕ) : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 120).mp hz
    obtain ⟨m, hm⟩ := hd
    refine ⟨-m, ?_⟩
    have hq : (a : ℚ) ^ 3 * ((a : ℚ) ^ 4 - 1) = 120 * m := by
      have h := congrArg (Int.cast : ℤ → ℚ) hm
      push_cast at h
      linarith
    simp only [show 2 * 2 = 4 from rfl, show 2 + 1 = 3 from rfl, e4, Nat.cast_ofNat]
    push_cast
    linarith
