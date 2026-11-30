-- Prove2me | solution 1 for FoundationsML.ModelSelection.balanced_subgradients_of_phi_loss_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:51:16.069415+00:00
-- url     : https://prove2.me/submissions/b0908518-e3e4-45c6-b345-ea523cb679bc

import Mathlib

open Set Filter Topology

namespace FoundationsML.ModelSelection.NEC411Aux

/-- Slope comparison from a one-sided optimality inequality. -/
lemma slope_cmp (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ univ Φ) (α β x y : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ s > 0, α * (Φ x - Φ (x - s)) ≤ β * (Φ (y + s) - Φ y))
    (t₁ t₂ : ℝ) (ht₁ : t₁ < x) (ht₂ : y < t₂) :
    α * slope Φ x t₁ ≤ β * slope Φ y t₂ := by
  set s := min (x - t₁) (t₂ - y) with hs_def
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hs1 : s ≤ x - t₁ := min_le_left _ _
  have hs2 : s ≤ t₂ - y := min_le_right _ _
  have m1 : slope Φ x t₁ ≤ slope Φ x (x - s) :=
    hΦ.slope_mono (mem_univ x) ⟨mem_univ _, by simp; linarith⟩ ⟨mem_univ _, by simp; linarith⟩
      (by linarith)
  have m2 : slope Φ y (y + s) ≤ slope Φ y t₂ :=
    hΦ.slope_mono (mem_univ y) ⟨mem_univ _, by simp; linarith⟩ ⟨mem_univ _, by simp; linarith⟩
      (by linarith)
  have e1 : slope Φ x (x - s) = (Φ x - Φ (x - s)) / s := by
    have hs0 : s ≠ 0 := hs.ne'
    rw [slope_def_field, show x - s - x = -s by ring, div_neg, ← neg_div, neg_sub]
  have e2 : slope Φ y (y + s) = (Φ (y + s) - Φ y) / s := by
    rw [slope_def_field, show y + s - y = s by ring]
  have key : α * ((Φ x - Φ (x - s)) / s) ≤ β * ((Φ (y + s) - Φ y) / s) := by
    rw [mul_div_assoc', mul_div_assoc']
    exact div_le_div_of_nonneg_right (h s hs) hs.le
  calc α * slope Φ x t₁ ≤ α * slope Φ x (x - s) := mul_le_mul_of_nonneg_left m1 hα
    _ = α * ((Φ x - Φ (x - s)) / s) := by rw [e1]
    _ ≤ β * ((Φ (y + s) - Φ y) / s) := key
    _ = β * slope Φ y (y + s) := by rw [e2]
    _ ≤ β * slope Φ y t₂ := mul_le_mul_of_nonneg_left m2 hβ

lemma deriv_cmp (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ univ Φ) (α β x y : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ s > 0, α * (Φ x - Φ (x - s)) ≤ β * (Φ (y + s) - Φ y)) :
    α * derivWithin Φ (Iio x) x ≤ β * derivWithin Φ (Ioi y) y := by
  have hx : x ∈ interior (univ : Set ℝ) := by simp
  have hy : y ∈ interior (univ : Set ℝ) := by simp
  have tL : Tendsto (slope Φ x) (𝓝[Iio x] x) (𝓝 (derivWithin Φ (Iio x) x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp
      (hΦ.hasDerivWithinAt_leftDeriv_of_mem_interior hx)
  have tR : Tendsto (slope Φ y) (𝓝[Ioi y] y) (𝓝 (derivWithin Φ (Ioi y) y)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp
      (hΦ.hasDerivWithinAt_rightDeriv_of_mem_interior hy)
  have step : ∀ t₂, y < t₂ → α * derivWithin Φ (Iio x) x ≤ β * slope Φ y t₂ := by
    intro t₂ ht₂
    refine le_of_tendsto (tL.const_mul α) ?_
    filter_upwards [self_mem_nhdsWithin] with t₁ ht₁
    exact slope_cmp Φ hΦ α β x y hα hβ h t₁ t₂ ht₁ ht₂
  refine ge_of_tendsto (tR.const_mul β) ?_
  filter_upwards [self_mem_nhdsWithin] with t₂ ht₂
  exact step t₂ ht₂

lemma subgrad_of_mem (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ univ Φ) (x v : ℝ)
    (h1 : derivWithin Φ (Iio x) x ≤ v) (h2 : v ≤ derivWithin Φ (Ioi x) x) :
    ∀ w, Φ x + v * (w - x) ≤ Φ w := by
  have hx : x ∈ interior (univ : Set ℝ) := by simp
  intro w
  rcases lt_trichotomy w x with hw | hw | hw
  · have := hΦ.slope_le_leftDeriv_of_mem_interior (mem_univ w) hx hw
    rw [slope_def_field] at this
    have hpos : 0 < x - w := by linarith
    have : (Φ x - Φ w) / (x - w) ≤ v := this.trans h1
    rw [div_le_iff₀ hpos] at this
    nlinarith
  · subst hw; simp
  · have := hΦ.rightDeriv_le_slope_of_mem_interior hx (mem_univ w) hw
    rw [slope_def_field] at this
    have hpos : 0 < w - x := by linarith
    have : v ≤ (Φ w - Φ x) / (w - x) := h2.trans this
    rw [le_div_iff₀ hpos] at this
    nlinarith

end FoundationsML.ModelSelection.NEC411Aux

open FoundationsML.ModelSelection.NEC411Aux in
theorem solution (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (η u : ℝ)
    (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hmin : ∀ w, η * Φ (-u) + (1 - η) * Φ u ≤ η * Φ (-w) + (1 - η) * Φ w) :
    ∃ v₁ v₂ : ℝ, (∀ w, Φ (-u) + v₁ * (w - (-u)) ≤ Φ w) ∧ (∀ w, Φ u + v₂ * (w - u) ≤ Φ w) ∧
      η * v₁ = (1 - η) * v₂ := by
  obtain ⟨h0, h1⟩ := hη
  have h1' : 0 ≤ 1 - η := by linarith
  set a₁ := derivWithin Φ (Iio (-u)) (-u)
  set b₁ := derivWithin Φ (Ioi (-u)) (-u)
  set a₂ := derivWithin Φ (Iio u) u
  set b₂ := derivWithin Φ (Ioi u) u
  have hab₁ : a₁ ≤ b₁ := hΦ.leftDeriv_le_rightDeriv_of_mem_interior (by simp)
  have hab₂ : a₂ ≤ b₂ := hΦ.leftDeriv_le_rightDeriv_of_mem_interior (by simp)
  have c1 : η * a₁ ≤ (1 - η) * b₂ := by
    refine deriv_cmp Φ hΦ η (1 - η) (-u) u h0 h1' (fun s hs => ?_)
    have := hmin (u + s)
    have e : -(u + s) = -u - s := by ring
    rw [e] at this; linarith
  have c2 : (1 - η) * a₂ ≤ η * b₁ := by
    refine deriv_cmp Φ hΦ (1 - η) η u (-u) h1' h0 (fun s hs => ?_)
    have := hmin (u - s)
    have e : -(u - s) = -u + s := by ring
    rw [e] at this; linarith
  rcases eq_or_lt_of_le h0 with hη0 | hη0
  · subst hη0
    refine ⟨a₁, 0, subgrad_of_mem Φ hΦ _ _ le_rfl hab₁,
      subgrad_of_mem Φ hΦ _ _ (by linarith) (by linarith), by ring⟩
  rcases eq_or_lt_of_le h1 with hη1 | hη1
  · subst hη1
    refine ⟨0, a₂, subgrad_of_mem Φ hΦ _ _ (by linarith) (by linarith),
      subgrad_of_mem Φ hΦ _ _ le_rfl hab₂, by ring⟩
  have hq : 0 < 1 - η := by linarith
  set z := max (η * a₁) ((1 - η) * a₂)
  have z1 : η * a₁ ≤ z := le_max_left _ _
  have z2 : (1 - η) * a₂ ≤ z := le_max_right _ _
  have z3 : z ≤ η * b₁ := max_le (mul_le_mul_of_nonneg_left hab₁ h0) c2
  have z4 : z ≤ (1 - η) * b₂ := max_le c1 (mul_le_mul_of_nonneg_left hab₂ h1')
  refine ⟨z / η, z / (1 - η), subgrad_of_mem Φ hΦ _ _ ?_ ?_, subgrad_of_mem Φ hΦ _ _ ?_ ?_, ?_⟩
  · rw [le_div_iff₀ hη0]; linarith
  · rw [div_le_iff₀ hη0]; linarith
  · rw [le_div_iff₀ hq]; linarith
  · rw [div_le_iff₀ hq]; linarith
  · field_simp
