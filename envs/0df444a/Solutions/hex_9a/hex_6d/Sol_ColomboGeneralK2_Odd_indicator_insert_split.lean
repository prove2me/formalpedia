-- Prove2me | solution 1 for ColomboGeneralK2.Odd.indicator_insert_split
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:21:49.58314+00:00
-- url     : https://prove2.me/submissions/476fffd7-70fa-4f6b-8839-28c8416ec9e1

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(a b τ y : ℝ) (haτ : a < τ) (hτb : τ ≤ b) :
    (if a ≤ y ∧ y < b then (1 : ℝ) else 0) =
      1 * (if a ≤ y ∧ y < τ then 1 else 0)
      + (if b = τ then 0 else 1) * (if τ ≤ y ∧ y < b then 1 else 0) := by
  by_cases h1 : a ≤ y ∧ y < b
  · rw [if_pos h1]
    by_cases h2 : y < τ
    · rw [if_pos ⟨h1.1, h2⟩]
      have : ¬ (τ ≤ y ∧ y < b) := fun h => by linarith [h.1]
      rw [if_neg this]; ring
    · rw [if_neg (fun h => h2 h.2)]
      have hb : b ≠ τ := by intro h; push_neg at h2; linarith [h1.2]
      rw [if_neg hb, if_pos ⟨not_lt.mp h2, h1.2⟩]; ring
  · rw [if_neg h1]
    have h2 : ¬ (a ≤ y ∧ y < τ) := fun h => h1 ⟨h.1, by linarith [h.2]⟩
    have h4 : ¬ (τ ≤ y ∧ y < b) := fun h => h1 ⟨by linarith [h.1], h.2⟩
    rw [if_neg h2, if_neg h4]; ring
