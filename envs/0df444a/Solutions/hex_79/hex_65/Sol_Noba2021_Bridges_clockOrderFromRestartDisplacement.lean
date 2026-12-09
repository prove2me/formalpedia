-- Prove2me | solution 1 for Noba2021.Bridges.clockOrderFromRestartDisplacement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:33:33.17068+00:00
-- url     : https://prove2.me/submissions/6bedd1d0-0d28-4572-a4af-56d5626bded0

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U D : ℕ → Ω → WithTop ℝ≥0)
    (hTopD : ∀ i ω, U i ω = ⊤ → D i ω = ⊤)
    (hTopU : ∀ i ω, D i ω = ⊤ → U (i+1) ω = ⊤)
    (hD : ∀ i, ∀ᵐ ω ∂P, ∀ s : ℝ≥0, U i ω = (s:WithTop ℝ≥0) →
      ∃ Δ : ℝ≥0∞, (D i ω:ℝ≥0∞)=(s:ℝ≥0∞)+Δ)
    (hU : ∀ i, ∀ᵐ ω ∂P, ∀ s : ℝ≥0, D i ω = (s:WithTop ℝ≥0) →
      ∃ Δ : ℝ≥0∞, (U (i+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+Δ) :
    ∀ᵐ ω ∂P, (∀ i, U i ω ≤ D i ω ∧ D i ω ≤ U (i+1) ω) ∧
      Monotone (fun i => U i ω) ∧ Monotone (fun i => D i ω) := by
  filter_upwards [ae_all_iff.mpr hD,ae_all_iff.mpr hU] with ω h₁ h₂
  have H (i : ℕ) : U i ω ≤ D i ω ∧ D i ω ≤ U (i+1) ω := by
    constructor
    · cases h : U i ω with
      | top => rw [hTopD i ω h]
      | coe s =>
        obtain ⟨Δ,hΔ⟩ := h₁ i s h
        change (s:ℝ≥0∞) ≤ (D i ω:ℝ≥0∞)
        rw [hΔ]
        exact le_self_add
    · cases h : D i ω with
      | top => rw [hTopU i ω h]
      | coe s =>
        obtain ⟨Δ,hΔ⟩ := h₂ i s h
        change (s:ℝ≥0∞) ≤ (U (i+1) ω:ℝ≥0∞)
        rw [hΔ]
        exact le_self_add
  exact ⟨H,monotone_nat_of_le_succ (fun i => (H i).1.trans (H i).2),
    monotone_nat_of_le_succ (fun i => (H i).2.trans (H (i+1)).1)⟩
