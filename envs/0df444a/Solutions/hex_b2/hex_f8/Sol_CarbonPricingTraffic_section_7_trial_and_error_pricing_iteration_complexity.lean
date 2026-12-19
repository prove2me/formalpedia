-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_trial_and_error_pricing_iteration_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:52:09.947978+00:00
-- url     : https://prove2.me/submissions/c2ca3390-60a7-45fc-8dd3-fcd0da120f3f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_42.hex_31.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing_linear_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (κ : ℝ)
    (hdec : ∀ s t, 0 ≤ s → s ≤ t → t ≤ m →
      κ * (t - s) ≤ N.G1 g (xs s) - N.G1 g (xs t))
    (lam : ℕ → ℝ) (h0 : lam 0 = 0)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α * (N.G1 g (xs (lam k)) - B))) :
    (∀ k : ℕ, m - lam k ≤ Real.exp (-(α * κ * k)) * m) ∧
    (∀ ε > 0, ∀ k : ℕ, Real.log (m / ε) ≤ α * κ * k → m - lam k ≤ ε) := by
  obtain ⟨hadm, hrate⟩ := section_7_trial_and_error_pricing_linear_rate N τ μ hμ hsm g B α hα hαK
    xs hxs m hm κ hdec lam h0 hstep
  have hm0 : 0 ≤ m := hm.1.1
  have main : ∀ k : ℕ, m - lam k ≤ Real.exp (-(α * κ * k)) * m := by
    intro k
    rcases eq_or_lt_of_le hm0 with h | hpos
    · have := hrate k
      rw [← h, mul_zero] at this
      rw [← h, mul_zero]
      exact this
    · have hc := hadm hpos
      have hle : 1 - α * κ ≤ Real.exp (-(α * κ)) := by
        have := Real.add_one_le_exp (-(α * κ)); linarith
      have hpow : (1 - α * κ) ^ k ≤ Real.exp (-(α * κ * k)) := by
        calc (1 - α * κ) ^ k ≤ Real.exp (-(α * κ)) ^ k := pow_le_pow_left₀ hc hle k
          _ = Real.exp (-(α * κ * k)) := by rw [← Real.exp_nat_mul]; ring_nf
      calc m - lam k ≤ (1 - α * κ) ^ k * m := hrate k
        _ ≤ Real.exp (-(α * κ * k)) * m := mul_le_mul_of_nonneg_right hpow hm0
  refine ⟨main, fun ε hε k hk => ?_⟩
  have hmk := main k
  rcases eq_or_lt_of_le hm0 with h | hpos
  · rw [← h, mul_zero] at hmk; linarith
  · have hexp : Real.exp (-(α * κ * k)) ≤ ε / m := by
      have h1 : Real.exp (-(α * κ * k)) ≤ Real.exp (-Real.log (m / ε)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg (Real.log _), Real.exp_log (div_pos hpos hε), inv_div] at h1
      exact h1
    calc m - lam k ≤ Real.exp (-(α * κ * k)) * m := hmk
      _ ≤ ε / m * m := mul_le_mul_of_nonneg_right hexp hm0
      _ = ε := div_mul_cancel₀ ε hpos.ne'
