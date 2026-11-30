-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.construction_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:39:11.429554+00:00
-- url     : https://prove2.me/submissions/c4d6c2c1-b7a5-470a-8408-bcf825a199a2

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (k d n b : ℕ) (A L : ℝ) (hk : 128 ≤ k) (hd : d = 4 * k) (hn : n = d ^ 2)
    (hb : b = d - 1) (hL1 : (k : ℝ) * A / 2 ≤ L) (hL2 : L ≤ k * A) :
    -- the hierarchy threshold τ = L/(4d) lies in [A/32, A/16]
    (A / 32 ≤ L / (4 * d) ∧ L / (4 * d) ≤ A / 16) ∧
    -- round one forms k + d > n/d new source SCCs
    n / d < k + d ∧
    -- an anchor covers k groups, a target vertex at most c = 64 < k
    64 < k ∧
    -- with M > 86 n, a target vertex (indegree at most 129) has normalized mass at most 3,
    -- so a whole cluster branch has normalized mass at most 3b < 3d
    (∀ M : ℕ, 86 * n < M → ∀ deg : ℕ, deg ≤ 129 →
      1 + ⌈(n : ℝ) * deg / M⌉₊ ≤ 3) ∧ 3 * b < 3 * d := by
  have hkR : (128 : ℝ) ≤ k := by exact_mod_cast hk
  have hdR : (d : ℝ) = 4 * k := by rw [hd]; push_cast; ring
  have hd0 : (0 : ℝ) < 4 * (d : ℝ) := by rw [hdR]; linarith
  refine ⟨⟨?_, ?_⟩, ?_, by omega, ?_, by omega⟩
  · rw [le_div_iff₀ hd0, hdR]; nlinarith
  · rw [div_le_iff₀ hd0, hdR]; nlinarith
  · rw [hn, hd, pow_two, Nat.mul_div_cancel _ (by omega)]; omega
  · intro M hM deg hdeg
    have hn0 : 0 < n := by rw [hn, hd]; positivity
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hMR : (86 : ℝ) * n < M := by exact_mod_cast hM
    have hdegR : (deg : ℝ) ≤ 129 := by exact_mod_cast hdeg
    have hnR : (0 : ℝ) ≤ n := by positivity
    have hle : (n : ℝ) * deg / M ≤ 2 := by
      rw [div_le_iff₀ hMpos]; nlinarith
    have := Nat.ceil_le.mpr (show (n : ℝ) * deg / M ≤ ((2 : ℕ) : ℝ) by exact_mod_cast hle)
    omega
