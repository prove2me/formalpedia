-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.lowerMaskedTerminalDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:11:43.648539+00:00
-- url     : https://prove2.me/submissions/dc2d448e-764b-40b2-9ad9-b0921ce85425

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (S : ℝ → Set Ω) (hS : Antitone S) (hmS : ∀ s, MeasurableSet (S s))
    (F : ℝ → Ω → ℝ) (hmF : ∀ s, Measurable (F s))
    (M : ℝ) (hBound : ∀ s ω, 0 ≤ F s ω ∧ F s ω ≤ M) (hM : 0 ≤ M)
    (s t : ℝ) (hst : s ≤ t) :
    (∫ ω, (S t).indicator (F t) ω ∂P) - (∫ ω, (S s).indicator (F s) ω ∂P) ≤
      ∫ ω in S s, F t ω-F s ω ∂P := by
  classical
  have hFi (s : ℝ) : Integrable (F s) P :=
    Integrable.of_mem_Icc _ _ (hmF s).aemeasurable (ae_of_all _ (hBound s))
  rw [← integral_sub ((hFi t).indicator (hmS t)) ((hFi s).indicator (hmS s)),
    ← integral_indicator (hmS s)]
  apply integral_mono ((hFi t).indicator (hmS t) |>.sub ((hFi s).indicator (hmS s)))
    (((hFi t).sub (hFi s)).indicator (hmS s))
  intro ω
  simp only [Pi.sub_apply]
  by_cases ht : ω ∈ S t
  · have hs : ω ∈ S s := hS hst ht
    rw [indicator_of_mem ht,indicator_of_mem hs,indicator_of_mem hs]
    rfl
  · rw [indicator_of_notMem ht]
    by_cases hs : ω ∈ S s
    · rw [indicator_of_mem hs,indicator_of_mem hs]
      simp only [Pi.sub_apply]
      linarith [(hBound t ω).1]
    · rw [indicator_of_notMem hs,indicator_of_notMem hs,sub_zero]
