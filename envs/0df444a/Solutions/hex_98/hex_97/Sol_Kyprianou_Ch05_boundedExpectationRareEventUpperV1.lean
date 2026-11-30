-- Prove2me | solution 1 for Kyprianou.Ch05.boundedExpectationRareEventUpperV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:07:27.016884+00:00
-- url     : https://prove2.me/submissions/7df7866a-87b9-40e6-8969-d9e1e3a5f158

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Bounded nonnegative expectation controlled by a rare bad event. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → Real) (hf : AEMeasurable f P)
    (B : Set Ω) (hB : NullMeasurableSet B P) (c : Real) (hc : 0 ≤ c)
    (h01 : ∀ᵐ w ∂P, 0 ≤ f w ∧ f w ≤ 1)
    (hgood : ∀ᵐ w ∂P, w ∉ B → f w ≤ c) :
    (∫ w, f w ∂P) ≤ (P B).toReal+c := by
  have hI : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable 1
    (h01.mono fun w h => by simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
  have hInd : Integrable (B.indicator (fun _ : Ω => (1 : Real))) P :=
    (integrable_const 1).indicator₀ hB
  calc
    _ ≤ ∫ w, B.indicator (fun _ : Ω => (1 : Real)) w+c ∂P := by
      apply integral_mono_ae hI (hInd.add (integrable_const c))
      filter_upwards [h01,hgood] with w h hG
      change f w ≤ B.indicator (fun _ : Ω => (1 : Real)) w + c
      by_cases hw : w ∈ B
      · rw [indicator_of_mem hw]
        linarith [h.2]
      · rw [indicator_of_notMem hw,zero_add]
        exact hG hw
    _ = _ := by
      rw [integral_add hInd (integrable_const c),integral_indicator₀ hB,
      setIntegral_const,integral_const,smul_eq_mul,smul_eq_mul]
      simp [Measure.real]
