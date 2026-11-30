-- Prove2me | solution 1 for FoundationsML.ModelSelection.zero_minimizes_phi_loss_iff_eta_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:28:55.640628+00:00
-- url     : https://prove2.me/submissions/9417a795-eb45-4562-897f-6433832c09d3

import Mathlib
import Theorems.hex_8a.hex_bb.Thm_FoundationsML_ModelSelection_balanced_subgradients_of_phi_loss_minimizer
import Theorems.hex_0c.hex_e5.Thm_FoundationsML_ModelSelection_phi_loss_half_ge_phi_zero

open Filter Topology Set

namespace FoundationsML.ModelSelection.ZMAux

/-- A subgradient at a point of differentiability equals the derivative. -/
lemma subgrad_eq_deriv (Φ : ℝ → ℝ) (d v : ℝ) (hd : HasDerivAt Φ d 0)
    (hv : ∀ w, Φ 0 + v * (w - 0) ≤ Φ w) : v = d := by
  have hs : Tendsto (slope Φ 0) (𝓝[≠] 0) (𝓝 d) := hd.tendsto_slope
  have h1 : Tendsto (slope Φ 0) (𝓝[>] 0) (𝓝 d) := hs.mono_left (nhdsWithin_mono _ (by
    intro t ht; exact ne_of_gt ht))
  have h2 : Tendsto (slope Φ 0) (𝓝[<] 0) (𝓝 d) := hs.mono_left (nhdsWithin_mono _ (by
    intro t ht; exact ne_of_lt ht))
  have le1 : v ≤ d := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [slope_def_field, le_div_iff₀ (by linarith)]
    have := hv t; linarith
  have le2 : d ≤ v := by
    refine le_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [slope_def_field, div_le_iff_of_neg (by linarith)]
    have := hv t; linarith
  exact le_antisymm le1 le2

end FoundationsML.ModelSelection.ZMAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.ZMAux in
theorem solution (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (d : ℝ) (hd : HasDerivAt Φ d 0)
    (hd0 : 0 < d) (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (∀ w, η * Φ (-0) + (1 - η) * Φ 0 ≤ η * Φ (-w) + (1 - η) * Φ w) ↔ η = 1 / 2 := by
  constructor
  · intro hmin
    obtain ⟨v₁, v₂, h₁, h₂, hbal⟩ :=
      balanced_subgradients_of_phi_loss_minimizer Φ hΦ η 0 hη hmin
    have e₁ : v₁ = d := subgrad_eq_deriv Φ d v₁ hd (by simpa using h₁)
    have e₂ : v₂ = d := subgrad_eq_deriv Φ d v₂ hd h₂
    rw [e₁, e₂] at hbal
    have : (2 * η - 1) * d = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · rintro rfl w
    have := phi_loss_half_ge_phi_zero Φ hΦ w
    simp only [neg_zero]
    linarith
