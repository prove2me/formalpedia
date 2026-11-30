-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.bridge_leaves_force_mark
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:09:50.068633+00:00
-- url     : https://prove2.me/submissions/fc031bd9-0fe3-4d4c-b665-cf1b508a15fd

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (n M d : ℕ) (hn : 1 ≤ n) (hM1 : 18 * n < M) (hd : 1 ≤ d) :
    -- a bridge leaf has indegree 1 + 32 = 33 (its heavy parent arc and 32 circulant arcs);
    -- its normalized mass a = 1 + ⌈33 n / M⌉ is two or three ...
    2 ≤ 1 + ⌈(n : ℝ) * 33 / M⌉₊ ∧ 1 + ⌈(n : ℝ) * 33 / M⌉₊ ≤ 3 ∧
    -- ... so the 10 d leaves of a bridge retain more than the threshold 3d and force a mark
    3 * d < 10 * d * (1 + ⌈(n : ℝ) * 33 / M⌉₊) := by
  have hMpos : (0 : ℝ) < M := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM1R : 18 * (n : ℝ) < M := by exact_mod_cast hM1
  have hpos : 0 < (n : ℝ) * 33 / M := by positivity
  have hle2 : (n : ℝ) * 33 / M ≤ 2 := by
    rw [div_le_iff₀ hMpos]; nlinarith
  have hc1 : 1 ≤ ⌈(n : ℝ) * 33 / M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hc2 : ⌈(n : ℝ) * 33 / M⌉₊ ≤ 2 := Nat.ceil_le.mpr (by exact_mod_cast hle2)
  refine ⟨by omega, by omega, ?_⟩
  have : 2 ≤ 1 + ⌈(n : ℝ) * 33 / M⌉₊ := by omega
  calc 3 * d < 10 * d * 2 := by omega
    _ ≤ 10 * d * (1 + ⌈(n : ℝ) * 33 / M⌉₊) := Nat.mul_le_mul_left _ this
