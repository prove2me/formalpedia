-- Prove2me | solution 1 for Noba2021.Bridges.independentExponentialClockNoTie
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T22:25:00.323479+00:00
-- url     : https://prove2.me/submissions/dcc00015-a877-4724-9694-5b256e1481f3

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℝ) (hr : 0<r)
    (τ : Ω → ℝ) (hτ : Measurable τ) :
    (P.prod (expMeasure r)) {p : Ω × ℝ | p.2=τ p.1}=0 := by
  haveI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hsing : ∀ x : ℝ, expMeasure r {x} = 0 := by
    intro x
    have h : NullSingletonClass (expMeasure r) := by
      unfold expMeasure gammaMeasure
      infer_instance
    exact measure_singleton x
  have hmeas : MeasurableSet {p : Ω × ℝ | p.2 = τ p.1} :=
    measurableSet_eq_fun measurable_snd (hτ.comp measurable_fst)
  have hsec : ∀ ω : Ω, Prod.mk ω ⁻¹' {p : Ω × ℝ | p.2 = τ p.1} = {τ ω} := by
    intro ω
    ext y
    simp
  rw [Measure.prod_apply hmeas]
  simp [hsec, hsing]
