-- Prove2me | solution 1 for Kyprianou.Ch05.positiveCountSectionTransfersPolarityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:58:54.521059+00:00
-- url     : https://prove2.me/submissions/13558211-51a8-49c6-8b02-b3001746251b

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.NNReal.Defs
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- If the perturbed process never returns to zero, almost every section of its zero-hit event has zero measure. A positive-time hit of x by the original path supplies a positive-measure count-one section, contradicting this. No measurable selection of the original hitting time is needed. -/
theorem solution
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Λ → ℕ) (x : ℝ)
    (hOne : ∀ t : ℝ≥0, 0 < t → 0 < Q {v | N t v = 1})
    (hZero : (P.prod Q) {w : Ω × Λ |
      ∃ t : ℝ≥0, 0 < t ∧ X t w.1 - x * (N t w.2 : ℝ) = 0} = 0) :
    P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = x} = 0 := by
  let A : Set (Ω × Λ) := {w | ∃ t : ℝ≥0,
    0 < t ∧ X t w.1 - x * (N t w.2 : ℝ) = 0}
  have hsec : ∀ᵐ w ∂P, Q (Prod.mk w ⁻¹' A) = 0 :=
    Measure.measure_ae_null_of_prod_null hZero
  apply measure_mono_null (t := {w | ¬ Q (Prod.mk w ⁻¹' A) = 0})
    ?_ (ae_iff.mp hsec)
  rintro w ⟨t, ht, hx⟩ hnull
  have hsub : {v | N t v = 1} ⊆ Prod.mk w ⁻¹' A := by
    intro v hv
    refine ⟨t, ht, ?_⟩
    change X t w - x * (N t v : ℝ) = 0
    rw [hx, hv]
    simp
  exact (hOne t ht).not_ge ((measure_mono hsub).trans_eq hnull)

