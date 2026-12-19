-- Prove2me | solution 1 for PriorAgnosticAgg.kong_eq_fAlphaGamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:34.176731+00:00
-- url     : https://prove2.me/submissions/9547bba4-c9ae-4695-b462-da24707d1e28

import Mathlib
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

namespace PriorAgnosticAgg

theorem kong_eq_fAlphaGamma (lamh μ x₁ x₂ : ℝ) (hμ : μ ∈ Set.Ioo (0:ℝ) 1)
    (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1) (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    (1 - μ) ^ (2 * lamh - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * lamh - 1) * x₁ * x₂ + μ ^ (2 * lamh - 1) * (1 - x₁) * (1 - x₂))
      = fAlphaGamma 1 (2 * lamh - 1) μ x₁ x₂ := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  obtain ⟨h10, h11⟩ := h₁
  obtain ⟨h20, h21⟩ := h₂
  unfold fAlphaGamma
  rw [if_neg (by linarith), if_neg (by linarith),
    if_neg (by intro h; rcases h with h | h <;> linarith [h.1, h.2]),
    if_neg (by intro h; rcases h with h | h <;> linarith),
    if_neg (by intro h; rcases h with h | h <;> linarith), Real.rpow_one, Real.rpow_one,
    Real.div_rpow hμ0.le (by linarith)]
  have hA : 0 < (1 - μ) ^ (2 * lamh - 1) := Real.rpow_pos_of_pos (by linarith) _
  have hB : 0 < μ ^ (2 * lamh - 1) := Real.rpow_pos_of_pos hμ0 _
  have h1x : 0 < 1 - x₁ := by linarith
  have h2x : 0 < 1 - x₂ := by linarith
  field_simp

theorem standard_bayes_eq_fAlphaGamma (μ x₁ x₂ : ℝ) (hμ : μ ∈ Set.Ioo (0:ℝ) 1)
    (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1) (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)
      = fAlphaGamma 1 1 μ x₁ x₂ := by
  have h := kong_eq_fAlphaGamma 1 μ x₁ x₂ hμ h₁ h₂
  norm_num at h
  rw [← h]
  ring_nf

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (lamh μ x₁ x₂ : ℝ) (hμ : μ ∈ Set.Ioo (0:ℝ) 1)
    (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1) (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    (1 - μ) ^ (2 * lamh - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * lamh - 1) * x₁ * x₂ + μ ^ (2 * lamh - 1) * (1 - x₁) * (1 - x₂))
      = fAlphaGamma 1 (2 * lamh - 1) μ x₁ x₂ :=
  kong_eq_fAlphaGamma lamh μ x₁ x₂ hμ h₁ h₂
