-- Prove2me | solution 1 for Mata2024.Bridges.transferSuffixValidEvent
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:49:32.312132+00:00
-- url     : https://prove2.me/submissions/3f64fe10-42a6-4b0f-8bf8-6e45d4d1c49e

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false


theorem solution {Ω C U : Type} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace U]
    (P : Measure Ω) (T : Set Ω)
    (Y : Ω→C×U) (hmY : Measurable Y) (μ : Measure C) (ν : Measure U) [SFinite ν]
    (hLaw : (P.restrict T).map Y = μ.prod ν)
    (K : Set U) (hmK : MeasurableSet K) (hK : ν Kᶜ = 0) :
    ∀ᵐ ω ∂P.restrict T, (Y ω).2 ∈ K := by
  rw [ae_iff]
  have hs : MeasurableSet ((univ : Set C) ×ˢ Kᶜ) := MeasurableSet.univ.prod hmK.compl
  have e : {ω | ¬ (Y ω).2 ∈ K} = Y ⁻¹' (univ ×ˢ Kᶜ) := by ext ω; simp
  rw [e, ← Measure.map_apply hmY hs, hLaw, Measure.prod_prod, hK, mul_zero]
