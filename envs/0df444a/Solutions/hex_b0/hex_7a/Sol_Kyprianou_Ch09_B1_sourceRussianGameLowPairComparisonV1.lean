-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameLowPairComparisonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:26:08.85133+00:00
-- url     : https://prove2.me/submissions/9167d9b3-a7db-48d1-b061-5328dfb9f3cd

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal
open Kyprianou.Ch09.B1

/-- Comparing the unclipped candidate with the actual Russian-game payoff
uses only the obstacle bounds and the exact contacts of the two strategies.
Both infinite stops produce the same zero terminal payoff. -/
theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (q x z δ : ℝ) (v : ℝ → ℝ)
    (w : Ω) (τ σ : Ω → WithTop ℝ≥0) :
    let ρ := min (τ w) (σ w)
    let A := fun t : ℝ≥0 => Real.exp (-q * (t : ℝ) + X t w)
    let Y := fun t : ℝ≥0 => max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w
    let G := match ρ with
      | ⊤ => 0
      | (t : ℝ≥0) => A t * v (Y t)
    (∀ t, 0 ≤ Y t) →
    (∀ y ≥ 0, Real.exp y ≤ v y ∧ v y ≤ Real.exp y + δ) →
    (∀ y ≥ z, v y = Real.exp y) → v 0 = 1 + δ →
    ((∀ t : ℝ≥0, τ w = ↑t → z ≤ Y t) → G ≤ russianGameGain X q x δ τ σ w) ∧
    ((∀ t : ℝ≥0, σ w = ↑t → Y t = 0) → russianGameGain X q x δ τ σ w ≤ G) := by
  intro ρ A Y G hY hOb hL hU
  have hA (t : ℝ≥0) : 0 ≤ A t := Real.exp_nonneg _
  have hEq (t : ℝ≥0) :
      A t * Real.exp (Y t) = Real.exp (-q * (t : ℝ) + max x (pathSupAt X t w)) := by
    unfold A Y
    rw [← Real.exp_add]
    congr 1
    ring
  have hEq' (t : ℝ≥0) :
      A t * (Real.exp (Y t) + δ) = Real.exp (-q * (t : ℝ)) *
        (Real.exp (max x (pathSupAt X t w)) + δ * Real.exp (X t w)) := by
    rw [mul_add,hEq,Real.exp_add (-q * (t : ℝ)),mul_add]
    unfold A
    rw [Real.exp_add]
    ring
  unfold russianGameGain
  by_cases hc : τ w ≤ σ w
  · rw [if_pos hc]
    have hm : ρ = τ w := min_eq_left hc
    unfold G
    rw [hm]
    unfold russianGain
    cases ht : τ w with
    | top => simp
    | coe t =>
      let L := Real.exp (-q*t + max x (pathSupAt X (↑t : WithTop ℝ≥0) w))
      change ((∀ t' : ℝ≥0, (t : WithTop ℝ≥0) = ↑t' → z ≤ Y t') →
        A t * v (Y t) ≤ L) ∧ ((∀ t' : ℝ≥0, σ w = ↑t' → Y t' = 0) → L ≤ A t * v (Y t))
      unfold L
      rw [← hEq t]
      refine ⟨?_, fun _ => mul_le_mul_of_nonneg_left (hOb _ (hY t)).1 (hA t)⟩
      intro hh
      rw [hL _ (hh t rfl)]
  · rw [if_neg hc]
    have hm : ρ = σ w := min_eq_right (le_of_not_ge hc)
    unfold G
    rw [hm]
    cases ht : σ w with
    | top => simp
    | coe t =>
      let H := Real.exp (-q*t) * (Real.exp (max x (pathSupAt X (↑t : WithTop ℝ≥0) w)) + δ*Real.exp (X t w))
      change ((∀ t' : ℝ≥0, τ w = ↑t' → z ≤ Y t') → A t * v (Y t) ≤ H) ∧
        ((∀ t' : ℝ≥0, (t : WithTop ℝ≥0) = ↑t' → Y t' = 0) → H ≤ A t * v (Y t))
      unfold H
      rw [← hEq' t]
      refine ⟨fun _ => mul_le_mul_of_nonneg_left (hOb _ (hY t)).2 (hA t),?_⟩
      intro hh
      rw [hh t rfl, hU, Real.exp_zero]
