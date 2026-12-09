-- Prove2me | solution 2 for Renaud2019.Parisian.Bridges.lowerMaskedTerminalDifference
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:11:52.682613+00:00
-- url     : https://prove2.me/submissions/731b9a6d-1a3a-4619-a6bc-25dd26c63fd5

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
  have hint : ∀ r, Integrable (F r) P := fun r =>
    Integrable.mono' (integrable_const M) (hmF r).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hBound r ω).1]; exact (hBound r ω).2)
  rw [integral_indicator (hmS t), integral_indicator (hmS s),
    integral_sub (hint t).integrableOn (hint s).integrableOn]
  have : ∫ ω in S t, F t ω ∂P ≤ ∫ ω in S s, F t ω ∂P :=
    setIntegral_mono_set (hint t).integrableOn (ae_of_all _ fun ω => (hBound t ω).1)
      (Filter.Eventually.of_forall (hS hst))
  linarith
#print axioms solution
