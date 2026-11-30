-- Prove2me | solution 1 for Kyprianou.Ch05.poissonNullMarkRegionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:29:13.389586+00:00
-- url     : https://prove2.me/submissions/773d9b7a-8758-4446-adf0-1dffc1b441c1

import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {E Λ : Type} [MeasurableSpace E] [Nonempty E] [MeasurableSpace Λ]
    (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (B : Set E) (hB : MeasurableSet B) (hzero : Pi B = 0) :
    ∀ᵐ w ∂Q, poissonRandomMeasure K Z w ((univ : Set ℝ) ×ˢ B) = 0 := by
  let R : Set (ℝ × E) := univ ×ˢ B
  have hR : MeasurableSet R := MeasurableSet.univ.prod hB
  have hm := measurable_poissonRandomMeasure_apply hd.measurable_count hd.measurable_point hR
  have he := lintegral_poissonRandomMeasure_apply hd hR
  have hz : ((volume : Measure ℝ).prod Pi) R = 0 := by
    rw [show R = univ ×ˢ B from rfl, Measure.prod_prod, hzero, mul_zero]
  rw [hz] at he
  exact (lintegral_eq_zero_iff hm).mp he
