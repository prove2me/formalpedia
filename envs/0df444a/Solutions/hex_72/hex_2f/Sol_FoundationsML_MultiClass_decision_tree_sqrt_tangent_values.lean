-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_sqrt_tangent_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:48:40.554047+00:00
-- url     : https://prove2.me/submissions/b6ce272d-368d-4f2a-be2e-0108a6a94942

import Mathlib

theorem solution :
    (∀ q Δ : ℝ, 0 < q - Δ → q - Δ < 1 →
      2 * Real.sqrt ((q - Δ) * (1 - (q - Δ))) +
          Δ * ((1 - 2 * (q - Δ)) / Real.sqrt ((q - Δ) * (1 - (q - Δ)))) =
        (2 * q * (1 - q + Δ) - Δ) / Real.sqrt ((q - Δ) * (1 - q + Δ))) ∧
    (∀ γ q τ : ℝ, 0 ≤ γ → 0 < q → q < 1 → 0 < τ → τ < 1 → 0 < 1 - γ * (1 - q) / (1 - τ) →
      2 * Real.sqrt ((q - γ * q * (1 - q) / (1 - τ)) * (1 - (q - γ * q * (1 - q) / (1 - τ)))) +
          γ * q * (1 - q) / (1 - τ) * ((1 - 2 * (q - γ * q * (1 - q) / (1 - τ))) /
            Real.sqrt ((q - γ * q * (1 - q) / (1 - τ)) * (1 - (q - γ * q * (1 - q) / (1 - τ))))) =
        2 * Real.sqrt (q * (1 - q)) * (1 + γ * q / (1 - τ) - γ / (2 * (1 - τ))) /
          Real.sqrt ((1 - γ * (1 - q) / (1 - τ)) * (1 + γ * q / (1 - τ)))) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1 / 5 →
      (1 - 5 / 6 * γ) / Real.sqrt (1 - 5 / 3 * γ) < (1 + 5 / 4 * γ) / Real.sqrt (1 + 5 / 2 * γ)) := by
  -- (85)-(88)
  have key : ∀ q Δ : ℝ, 0 < q - Δ → q - Δ < 1 →
      2 * Real.sqrt ((q - Δ) * (1 - (q - Δ))) +
          Δ * ((1 - 2 * (q - Δ)) / Real.sqrt ((q - Δ) * (1 - (q - Δ)))) =
        (2 * q * (1 - q + Δ) - Δ) / Real.sqrt ((q - Δ) * (1 - q + Δ)) := by
    intro q Δ h0 h1
    have hpos : 0 < (q - Δ) * (1 - (q - Δ)) := mul_pos h0 (by linarith)
    have hs : 0 < Real.sqrt ((q - Δ) * (1 - (q - Δ))) := Real.sqrt_pos.2 hpos
    have hss : Real.sqrt ((q - Δ) * (1 - (q - Δ))) ^ 2 = (q - Δ) * (1 - (q - Δ)) :=
      Real.sq_sqrt hpos.le
    rw [show (1 - q + Δ) = 1 - (q - Δ) by ring]
    field_simp
    rw [hss]
    ring
  refine ⟨key, ?_, ?_⟩
  · intro γ q τ hγ hq0 hq1 hτ0 hτ1 hA
    have h1τ : 0 < 1 - τ := by linarith
    set Δ := γ * q * (1 - q) / (1 - τ) with hΔ
    have hpΔ : q - Δ = q * (1 - γ * (1 - q) / (1 - τ)) := by rw [hΔ]; field_simp
    have hB : 0 < 1 + γ * q / (1 - τ) := by
      have : 0 ≤ γ * q / (1 - τ) := div_nonneg (mul_nonneg hγ hq0.le) h1τ.le
      linarith
    have h1pΔ : 1 - (q - Δ) = (1 - q) * (1 + γ * q / (1 - τ)) := by rw [hΔ]; field_simp; ring
    have h0 : 0 < q - Δ := by rw [hpΔ]; positivity
    have h1 : q - Δ < 1 := by
      have : 0 < 1 - (q - Δ) := by rw [h1pΔ]; exact mul_pos (by linarith) hB
      linarith
    rw [key q Δ h0 h1]
    have hden : (q - Δ) * (1 - q + Δ) =
        (q * (1 - q)) * ((1 - γ * (1 - q) / (1 - τ)) * (1 + γ * q / (1 - τ))) := by
      rw [show (1 - q + Δ) = 1 - (q - Δ) by ring, h1pΔ, hpΔ]; ring
    have hnum : 2 * q * (1 - q + Δ) - Δ =
        (2 * (q * (1 - q))) * (1 + γ * q / (1 - τ) - γ / (2 * (1 - τ))) := by
      rw [hΔ]; field_simp; try ring
    have ha : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
    have hAB : 0 < (1 - γ * (1 - q) / (1 - τ)) * (1 + γ * q / (1 - τ)) := mul_pos hA hB
    rw [hden, hnum, Real.sqrt_mul ha.le]
    have hsa : 0 < Real.sqrt (q * (1 - q)) := Real.sqrt_pos.2 ha
    have hsab : 0 < Real.sqrt ((1 - γ * (1 - q) / (1 - τ)) * (1 + γ * q / (1 - τ))) :=
      Real.sqrt_pos.2 hAB
    have hsq' : Real.sqrt (q * (1 - q)) * Real.sqrt (q * (1 - q)) = q * (1 - q) :=
      Real.mul_self_sqrt ha.le
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(2 * (1 + γ * q / (1 - τ) - γ / (2 * (1 - τ))) *
      Real.sqrt ((1 - γ * (1 - q) / (1 - τ)) * (1 + γ * q / (1 - τ))))) * hsq'
  · intro γ hγ0 hγ1
    have hu : 0 < 1 - 5 / 3 * γ := by linarith
    have hv : 0 < 1 + 5 / 2 * γ := by linarith
    have hX : 0 ≤ 1 - 5 / 6 * γ := by linarith
    have hY : 0 ≤ 1 + 5 / 4 * γ := by linarith
    rw [div_lt_div_iff₀ (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 hv)]
    have e1 : (1 - 5 / 6 * γ) * Real.sqrt (1 + 5 / 2 * γ) =
        Real.sqrt ((1 - 5 / 6 * γ) ^ 2 * (1 + 5 / 2 * γ)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hX]
    have e2 : (1 + 5 / 4 * γ) * Real.sqrt (1 - 5 / 3 * γ) =
        Real.sqrt ((1 + 5 / 4 * γ) ^ 2 * (1 - 5 / 3 * γ)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hY]
    rw [e1, e2]
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith [mul_pos (mul_pos hγ0 hγ0) (show (0:ℝ) < 1 - 5 * γ by linarith)]
