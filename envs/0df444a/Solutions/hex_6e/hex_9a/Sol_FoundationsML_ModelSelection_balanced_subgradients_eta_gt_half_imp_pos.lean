-- Prove2me | solution 1 for FoundationsML.ModelSelection.balanced_subgradients_eta_gt_half_imp_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:48:08.615486+00:00
-- url     : https://prove2.me/submissions/88d3d3f0-9dd6-45d2-974c-051498b308ba

import Mathlib
import Theorems.hex_e1.hex_e3.Thm_FoundationsML_ModelSelection_subgradient_monotone

open Set Filter Topology

namespace FoundationsML.ModelSelection.SGCAux

lemma deriv_subgrad (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ univ Φ) (d : ℝ) (hd : HasDerivAt Φ d 0) :
    ∀ w, Φ 0 + d * (w - 0) ≤ Φ w := by
  intro w
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have := hΦ.slope_le_of_hasDerivWithinAt_Iio (mem_univ w) (mem_univ 0) hw
      hd.hasDerivWithinAt
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    nlinarith
  · subst hw; simp
  · have := hΦ.le_slope_of_hasDerivWithinAt_Ioi (mem_univ 0) (mem_univ w) hw
      hd.hasDerivWithinAt
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    nlinarith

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

end FoundationsML.ModelSelection.SGCAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.SGCAux in
theorem solution (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (d : ℝ) (hd : HasDerivAt Φ d 0)
    (hd0 : 0 < d) (η u v₁ v₂ : ℝ) (hη : 1 / 2 < η) (hη1 : η ≤ 1)
    (hv₁ : ∀ w, Φ (-u) + v₁ * (w - (-u)) ≤ Φ w) (hv₂ : ∀ w, Φ u + v₂ * (w - u) ≤ Φ w)
    (hbal : η * v₁ = (1 - η) * v₂) :
    0 < u := by
  by_contra hc
  rw [not_lt] at hc
  rcases eq_or_lt_of_le hc with hu | hu
  · subst hu
    have e₁ : v₁ = d := subgrad_eq_deriv Φ d v₁ hd (by simpa using hv₁)
    have e₂ : v₂ = d := subgrad_eq_deriv Φ d v₂ hd hv₂
    rw [e₁, e₂] at hbal
    nlinarith
  · have hv21 : v₂ ≤ v₁ := subgradient_monotone Φ u (-u) v₂ v₁ (by linarith) hv₂ hv₁
    have hdv : d ≤ v₁ :=
      subgradient_monotone Φ 0 (-u) d v₁ (by linarith) (deriv_subgrad Φ hΦ d hd) hv₁
    have hv1 : 0 < v₁ := lt_of_lt_of_le hd0 hdv
    have a : (1 - η) * v₂ ≤ (1 - η) * v₁ := mul_le_mul_of_nonneg_left hv21 (by linarith)
    have b : (1 - η) * v₁ < η * v₁ := mul_lt_mul_of_pos_right (by linarith) hv1
    linarith
