-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.prop_5_1_elementary_steps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:43:46.52294+00:00
-- url     : https://prove2.me/submissions/c97c8048-67e2-4c7d-aaa2-d7e6105c0649

import Mathlib

namespace RLT136SB

/-- From Blasius' Satake parameters: `β + γ = λ`, `|β| = |γ| = √p` give `|λ| ≤ 2√p`. -/
theorem satake_bound (p : ℕ) (β γ lam : ℂ) (hsum : β + γ = lam)
    (hb : ‖β‖ = Real.sqrt p) (hg : ‖γ‖ = Real.sqrt p) : ‖lam‖ ≤ 2 * Real.sqrt p := by
  rw [← hsum]
  calc ‖β + γ‖ ≤ ‖β‖ + ‖γ‖ := norm_add_le _ _
    _ = 2 * Real.sqrt p := by rw [hb, hg]; ring

/-- The trivial eigenvalue `p + 1` exceeds the Ramanujan bound `2√p` for primes. -/
theorem trivial_exceeds (p : ℕ) (hp : p.Prime) : 2 * Real.sqrt p < (p : ℝ) + 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by positivity)
  have hs1 : 1 < Real.sqrt p := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  nlinarith [sq_nonneg (Real.sqrt p - 1)]

/-- Spectral gap (5.1): with `d = p + 1`, `2√p / d = 2√(d-1)/d` and the gap `1 - 2√(d-1)/d` is
positive. -/
theorem spectral_gap (p : ℕ) (hp : p.Prime) :
    2 * Real.sqrt p / ((p : ℝ) + 1) = 2 * Real.sqrt (((p + 1 : ℕ) : ℝ) - 1) / ((p + 1 : ℕ) : ℝ) ∧
    0 < 1 - 2 * Real.sqrt (((p + 1 : ℕ) : ℝ) - 1) / ((p + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have e : (((p + 1 : ℕ) : ℝ) - 1) = p := by push_cast; ring
  rw [e]
  refine ⟨by push_cast; ring, ?_⟩
  push_cast
  rw [sub_pos, div_lt_one hpos]
  exact trivial_exceeds p hp

end RLT136SB

theorem solution :
    (∀ (p : ℕ) (β γ lam : ℂ), β + γ = lam → ‖β‖ = Real.sqrt p → ‖γ‖ = Real.sqrt p →
      ‖lam‖ ≤ 2 * Real.sqrt p) ∧
    (∀ p : ℕ, p.Prime → 2 * Real.sqrt p < (p : ℝ) + 1) ∧
    (∀ p : ℕ, p.Prime →
      2 * Real.sqrt p / ((p : ℝ) + 1) = 2 * Real.sqrt (((p + 1 : ℕ) : ℝ) - 1) / ((p + 1 : ℕ) : ℝ) ∧
      0 < 1 - 2 * Real.sqrt (((p + 1 : ℕ) : ℝ) - 1) / ((p + 1 : ℕ) : ℝ)) :=
  ⟨RLT136SB.satake_bound, RLT136SB.trivial_exceeds, RLT136SB.spectral_gap⟩
