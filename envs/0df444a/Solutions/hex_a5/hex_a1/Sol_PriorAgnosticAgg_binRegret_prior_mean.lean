-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_prior_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:03:39.0916+00:00
-- url     : https://prove2.me/submissions/292b45fa-e35f-448d-8369-2fefb9cecd99

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

lemma term_le (w₁ w₂ θ₁ θ₂ c : ℝ) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (hθ : θ₁ ≤ θ₂) :
    (w₁ + w₂) * (c - wavg w₁ w₂ θ₁ θ₂) ^ 2 ≤
      (θ₁ + θ₂) * (w₁ * θ₁ + w₂ * θ₂) - θ₁ * θ₂ * (w₁ + w₂) - 2 * c * (w₁ * θ₁ + w₂ * θ₂)
        + c ^ 2 * (w₁ + w₂) := by
  rcases eq_or_lt_of_le (add_nonneg h₁ h₂) with hW | hW
  · have e1 : w₁ = 0 := by linarith
    have e2 : w₂ = 0 := by linarith
    subst e1; subst e2; simp
  · unfold wavg
    set W := w₁ + w₂ with hWdef
    set q := (w₁ * θ₁ + w₂ * θ₂) / W with hq
    have hWq : W * q = w₁ * θ₁ + w₂ * θ₂ := by rw [hq]; field_simp
    have hq1 : θ₁ ≤ q := by rw [hq, le_div_iff₀ hW]; nlinarith
    have hq2 : q ≤ θ₂ := by rw [hq, div_le_iff₀ hW]; nlinarith
    rw [← hWq]
    nlinarith [mul_nonneg hW.le (mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hq2))]

/-- Always outputting the prior mean `μ = (1-λ)θ₁ + λθ₂` has regret at most `1/4` on every
binary conditionally independent structure, and `1/4` is attained. -/
theorem binRegret_prior_mean :
    (∀ θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ, 0 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ 1 → lam ∈ Set.Icc (0:ℝ) 1 →
      u₁ ∈ Set.Icc (0:ℝ) 1 → v₁ ∈ Set.Icc (0:ℝ) 1 → u₂ ∈ Set.Icc (0:ℝ) 1 → v₂ ∈ Set.Icc (0:ℝ) 1 →
      binRegret (fun _ _ => (1 - lam) * θ₁ + lam * θ₂) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ 1 / 4) ∧
    binRegret (fun _ _ => (1 - 1/2) * 0 + 1/2 * 1) 0 1 (1/2) 0 1 0 1 = 1 / 4 := by
  refine ⟨?_, ?_⟩
  · intro θ₁ θ₂ lam u₁ v₁ u₂ v₂ h0 h12 h1 hl hu₁ hv₁ hu₂ hv₂
    obtain ⟨hl0, hl1⟩ := hl; obtain ⟨hu₁0, hu₁1⟩ := hu₁; obtain ⟨hv₁0, hv₁1⟩ := hv₁
    obtain ⟨hu₂0, hu₂1⟩ := hu₂; obtain ⟨hv₂0, hv₂1⟩ := hv₂
    unfold binRegret
    simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
    have nn : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ a * b := fun a b ha hb => mul_nonneg ha hb
    have t1 := term_le ((1 - lam) * u₁ * u₂) (lam * v₁ * v₂) θ₁ θ₂ ((1 - lam) * θ₁ + lam * θ₂)
      (by positivity) (by positivity) h12
    have t2 := term_le ((1 - lam) * u₁ * (1 - u₂)) (lam * v₁ * (1 - v₂)) θ₁ θ₂ ((1 - lam) * θ₁ + lam * θ₂)
      (nn _ _ (nn _ _ (by linarith) hu₁0) (by linarith)) (nn _ _ (nn _ _ hl0 hv₁0) (by linarith)) h12
    have t3 := term_le ((1 - lam) * (1 - u₁) * u₂) (lam * (1 - v₁) * v₂) θ₁ θ₂ ((1 - lam) * θ₁ + lam * θ₂)
      (nn _ _ (nn _ _ (by linarith) (by linarith)) hu₂0) (nn _ _ (nn _ _ hl0 (by linarith)) hv₂0) h12
    have t4 := term_le ((1 - lam) * (1 - u₁) * (1 - u₂)) (lam * (1 - v₁) * (1 - v₂)) θ₁ θ₂ ((1 - lam) * θ₁ + lam * θ₂)
      (nn _ _ (nn _ _ (by linarith) (by linarith)) (by linarith))
      (nn _ _ (nn _ _ hl0 (by linarith)) (by linarith)) h12
    have hD : 0 ≤ 1 - (θ₂ - θ₁) ^ 2 := by nlinarith
    linear_combination t1 + t2 + t3 + t4 + (1/4 : ℝ) * sq_nonneg (θ₂ + θ₁ - 2 * ((1 - lam) * θ₁ + lam * θ₂)) + (1/4 : ℝ) * hD
  · unfold binRegret
    simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
    norm_num [wavg]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ, 0 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ 1 → lam ∈ Set.Icc (0:ℝ) 1 →
      u₁ ∈ Set.Icc (0:ℝ) 1 → v₁ ∈ Set.Icc (0:ℝ) 1 → u₂ ∈ Set.Icc (0:ℝ) 1 → v₂ ∈ Set.Icc (0:ℝ) 1 →
      binRegret (fun _ _ => (1 - lam) * θ₁ + lam * θ₂) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ 1 / 4) ∧
    binRegret (fun _ _ => (1 - 1/2) * 0 + 1/2 * 1) 0 1 (1/2) 0 1 0 1 = 1 / 4 :=
  binRegret_prior_mean
