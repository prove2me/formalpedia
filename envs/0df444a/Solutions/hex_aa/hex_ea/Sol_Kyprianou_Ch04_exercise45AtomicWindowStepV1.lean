-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45AtomicWindowStepV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:25:00.460427+00:00
-- url     : https://prove2.me/submissions/97fc9753-b04b-41d2-9a2a-64003be0b9de

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- A finite unit-atom window gives the cumulative marked sum at earlier times. -/
theorem solution (μ : Measure (ℝ × ℝ)) (F : Finset (ℝ × ℝ))
    (B : Set ℝ) (H : NNReal)
    (hF : μ.restrict (Ioc (0 : ℝ) (H : ℝ) ×ˢ B) =
      ∑ p ∈ F, Measure.dirac p) (s : NNReal) (hs : s ≤ H) :
    (∫ p in Ioc (0 : ℝ) (s : ℝ) ×ˢ B, p.2 ∂μ) =
      ∑ p ∈ F, if p.1 ≤ (s : ℝ) then p.2 else 0 := by
  let R := Ioc (0 : ℝ) (H : ℝ) ×ˢ B
  let C : Set (ℝ × ℝ) := {p | p.1 ≤ (s : ℝ)}
  have hC : MeasurableSet C := measurableSet_le measurable_fst measurable_const
  have he : C ∩ R = Ioc (0 : ℝ) (s : ℝ) ×ˢ B := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.2.1.1,hp.1⟩,hp.2.2⟩
    · intro hp
      exact ⟨hp.1.2,⟨⟨hp.1.1,hp.1.2.trans (by exact_mod_cast hs)⟩,hp.2⟩⟩
  rw [← he, ← Measure.restrict_restrict hC, hF, ← integral_indicator hC]
  rw [integral_finsetSum_measure fun p _ => integrable_dirac (by simp)]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_dirac]
  simp [C, Set.indicator_apply]
