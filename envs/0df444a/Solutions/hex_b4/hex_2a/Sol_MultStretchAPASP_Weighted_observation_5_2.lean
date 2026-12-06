-- Prove2me | solution 1 for MultStretchAPASP.Weighted.observation_5_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:26:38.774353+00:00
-- url     : https://prove2.me/submissions/f42a88cf-3b65-4d10-bc2a-ae110119b593

import Mathlib
import Definitions.hex_e3.hex_63.Def_MultStretchAPASP_Weighted_MinPlus

set_option autoImplicit false

open scoped ENNReal NNReal

open MultStretchAPASP.Weighted in
theorem solution {α ι β : Type} (ε : ℝ) (hε : 0 < ε) (R : Finset α) (K : Finset ι)
    (C : Finset β) (M₁ : α → ι → ℝ≥0∞) (M₂ : ι → β → ℝ≥0∞) (off₁ off₂ : ℝ≥0)
    (h₁ : ∀ x ∈ R, ∀ k ∈ K, (off₁ : ℝ≥0∞) ≤ M₁ x k)
    (h₂ : ∀ k ∈ K, ∀ y ∈ C, (off₂ : ℝ≥0∞) ≤ M₂ k y)
    (M : α → β → ℝ≥0∞) (hM : IsOffsetShiftedOut ε R K C M₁ M₂ off₁ off₂ M) :
    ∀ x ∈ R, ∀ y ∈ C, minPlus K M₁ M₂ x y ≤ M x y := by
  obtain ⟨Mbar, happ, hMeq⟩ := hM
  intro x hx y hy
  rw [hMeq x hx y hy]
  refine le_trans ?_ (add_le_add (happ x hx y hy).1 le_rfl)
  unfold minPlus
  rw [ENNReal.iInf_add]
  refine le_iInf fun k => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hk => ?_
  refine le_trans (iInf₂_le k hk) ?_
  calc M₁ x k + M₂ k y
      ≤ (M₁ x k - (off₁ : ℝ≥0∞) + off₁) + (M₂ k y - (off₂ : ℝ≥0∞) + off₂) :=
        add_le_add le_tsub_add le_tsub_add
    _ = M₁ x k - (off₁ : ℝ≥0∞) + (M₂ k y - (off₂ : ℝ≥0∞)) + ((off₁ : ℝ≥0∞) + off₂) := by ring

#print axioms solution
