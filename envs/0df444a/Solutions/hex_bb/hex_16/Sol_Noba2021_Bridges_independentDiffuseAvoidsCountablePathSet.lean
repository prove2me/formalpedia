-- Prove2me | solution 1 for Noba2021.Bridges.independentDiffuseAvoidsCountablePathSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:17.542511+00:00
-- url     : https://prove2.me/submissions/48eb9789-ae93-49a7-abcd-a26e0e42eaf3

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ]
    (E : Set (Ω×ℝ)) (hE : MeasurableSet E)
    (hCount : ∀ᵐ ω ∂P, (Prod.mk ω ⁻¹' E).Countable) :
    (P.prod μ) E=0 := by
  rw [Measure.prod_apply hE]
  have h0 : (fun ω => μ (Prod.mk ω ⁻¹' E))=ᵐ[P] (fun _ => 0) :=
    hCount.mono (fun _ h => h.measure_zero μ)
  rw [lintegral_congr_ae h0,lintegral_zero]
