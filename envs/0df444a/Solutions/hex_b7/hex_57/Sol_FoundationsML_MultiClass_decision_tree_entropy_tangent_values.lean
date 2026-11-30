-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_entropy_tangent_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:34:51.082122+00:00
-- url     : https://prove2.me/submissions/01c486b0-66e8-4cbc-9ff0-789ed7c5c5c0

import Mathlib

theorem solution (γ q τ δ : ℝ) (hγ : 0 ≤ γ) (hq0 : 0 < q) (hq1 : q < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hδ : δ = γ * q * (1 - q) / (τ * (1 - τ)))
    (ha : 0 < 1 - γ * (1 - q) / (1 - τ)) (hb : 0 < 1 - γ * q / τ) :
    (-(q - τ * δ) * Real.log (q - τ * δ) - (1 - (q - τ * δ)) * Real.log (1 - (q - τ * δ)) +
        τ * δ * (Real.log (1 - (q - τ * δ)) - Real.log (q - τ * δ)) =
      (-q * Real.log q - (1 - q) * Real.log (1 - q)) -
        q * Real.log (1 - γ * (1 - q) / (1 - τ)) - (1 - q) * Real.log (1 + γ * q / (1 - τ))) ∧
    (-(q + (1 - τ) * δ) * Real.log (q + (1 - τ) * δ) -
          (1 - (q + (1 - τ) * δ)) * Real.log (1 - (q + (1 - τ) * δ)) -
        (1 - τ) * δ * (Real.log (1 - (q + (1 - τ) * δ)) - Real.log (q + (1 - τ) * δ)) =
      (-q * Real.log q - (1 - q) * Real.log (1 - q)) -
        q * Real.log (1 + γ * (1 - q) / τ) - (1 - q) * Real.log (1 - γ * q / τ)) := by
  have h1q : 0 < 1 - q := by linarith
  have h1τ : (1 - τ) ≠ 0 := by linarith
  have hτ : τ ≠ 0 := hτ0.ne'
  -- the general identity
  have key : ∀ p a b : ℝ, p = q * a → 1 - p = (1 - q) * b → 0 < a → 0 < b →
      -p * Real.log p - (1 - p) * Real.log (1 - p) + (q - p) * (Real.log (1 - p) - Real.log p) =
        (-q * Real.log q - (1 - q) * Real.log (1 - q)) - q * Real.log a - (1 - q) * Real.log b := by
    intro p a b hp hp1 ha0 hb0
    have lp : Real.log p = Real.log q + Real.log a := by
      rw [hp, Real.log_mul hq0.ne' ha0.ne']
    have lp1 : Real.log (1 - p) = Real.log (1 - q) + Real.log b := by
      rw [hp1, Real.log_mul h1q.ne' hb0.ne']
    rw [lp, lp1]
    rw [hp]
    ring
  constructor
  · have hb' : 0 < 1 + γ * q / (1 - τ) := by
      have : 0 ≤ γ * q / (1 - τ) := div_nonneg (mul_nonneg hγ hq0.le) (by linarith)
      linarith
    have := key (q - τ * δ) (1 - γ * (1 - q) / (1 - τ)) (1 + γ * q / (1 - τ))
      (by rw [hδ]; field_simp; try ring) (by rw [hδ]; field_simp; try ring) ha hb'
    rw [show q - (q - τ * δ) = τ * δ by ring] at this
    exact this
  · have ha' : 0 < 1 + γ * (1 - q) / τ := by
      have : 0 ≤ γ * (1 - q) / τ := div_nonneg (mul_nonneg hγ h1q.le) hτ0.le
      linarith
    have := key (q + (1 - τ) * δ) (1 + γ * (1 - q) / τ) (1 - γ * q / τ)
      (by rw [hδ]; field_simp; try ring) (by rw [hδ]; field_simp; try ring) ha' hb
    rw [show q - (q + (1 - τ) * δ) = -((1 - τ) * δ) by ring] at this
    linarith
