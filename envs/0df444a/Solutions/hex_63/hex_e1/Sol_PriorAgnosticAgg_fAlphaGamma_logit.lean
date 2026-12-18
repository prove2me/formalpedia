-- Prove2me | solution 1 for PriorAgnosticAgg.fAlphaGamma_logit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:09:50.529485+00:00
-- url     : https://prove2.me/submissions/4972f563-8744-40bf-a18b-fc5e3f98bbe8

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg

lemma log_odds_inv (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    Real.log ((1 - x) / x) = - Real.log (x / (1 - x)) := by
  rw [← Real.log_inv, inv_div]

theorem fAlphaGamma_logit (α γ μ x₁ x₂ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (h10 : 0 < x₁) (h11 : x₁ < 1)
    (h20 : 0 < x₂) (h21 : x₂ < 1) :
    Real.log (fAlphaGamma α γ μ x₁ x₂ / (1 - fAlphaGamma α γ μ x₁ x₂)) =
      α * Real.log (x₁ / (1 - x₁)) + α * Real.log (x₂ / (1 - x₂)) - γ * Real.log (μ / (1 - μ)) := by
  unfold fAlphaGamma
  rw [if_neg (by linarith), if_neg (by linarith), if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith), if_neg (by rintro (h | h) <;> linarith)]
  have hm : 0 < μ / (1 - μ) := div_pos hμ0 (by linarith)
  have h1 : 0 < (1 - x₁) / x₁ := div_pos (by linarith) h10
  have h2 : 0 < (1 - x₂) / x₂ := div_pos (by linarith) h20
  set R := (μ / (1 - μ)) ^ γ * ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ α with hR
  have hRp : 0 < R := by positivity
  have e : 1 / (1 + R) / (1 - 1 / (1 + R)) = R⁻¹ := by
    have : R ≠ 0 := hRp.ne'
    field_simp
    rw [add_sub_cancel_left, div_self this]
  rw [e, Real.log_inv, hR, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hm, Real.log_rpow h1, Real.log_rpow h2, log_odds_inv x₁ h10 h11, log_odds_inv x₂ h20 h21]
  ring

theorem fAlpha_logit (α x₁ x₂ : ℝ) (h10 : 0 < x₁) (h11 : x₁ < 1) (h20 : 0 < x₂) (h21 : x₂ < 1) :
    Real.log (fAlpha α x₁ x₂ / (1 - fAlpha α x₁ x₂)) =
      α * (Real.log (x₁ / (1 - x₁)) + Real.log (x₂ / (1 - x₂))) := by
  unfold fAlpha
  rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith), if_neg (by rintro (h | h) <;> linarith)]
  have h1 : 0 < (1 - x₁) / x₁ := div_pos (by linarith) h10
  have h2 : 0 < (1 - x₂) / x₂ := div_pos (by linarith) h20
  set R := ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ α with hR
  have hRp : 0 < R := by positivity
  have e : 1 / (1 + R) / (1 - 1 / (1 + R)) = R⁻¹ := by
    have : R ≠ 0 := hRp.ne'
    field_simp
    rw [add_sub_cancel_left, div_self this]
  rw [e, Real.log_inv, hR, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h1, Real.log_rpow h2, log_odds_inv x₁ h10 h11, log_odds_inv x₂ h20 h21]
  ring

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α γ μ x₁ x₂ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (h10 : 0 < x₁) (h11 : x₁ < 1)
    (h20 : 0 < x₂) (h21 : x₂ < 1) :
    Real.log (fAlphaGamma α γ μ x₁ x₂ / (1 - fAlphaGamma α γ μ x₁ x₂)) =
      α * Real.log (x₁ / (1 - x₁)) + α * Real.log (x₂ / (1 - x₂)) - γ * Real.log (μ / (1 - μ)) :=
  fAlphaGamma_logit α γ μ x₁ x₂ hμ0 hμ1 h10 h11 h20 h21
