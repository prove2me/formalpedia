-- Prove2me | solution 1 for Kyprianou.Ch05.probabilityComplementFromLowerMassV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:45:22.672147+00:00
-- url     : https://prove2.me/submissions/9e1c5b80-b631-4480-a350-9e55ff1c7836

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Probability bound for an event disjoint from a large null-measurable event. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (E B : Set Omega)
    (hE : NullMeasurableSet E P) (hB : B ⊆ Eᶜ)
    (c : ENNReal) (hc : c ≤ P E) :
    (P B).toReal ≤ 1-c.toReal := by
  have hfin : P E ≠ ⊤ := measure_ne_top P E
  have hp : P E ≤ 1 := prob_le_one
  have h1 := ENNReal.toReal_mono (measure_ne_top P Eᶜ) (measure_mono hB)
  rw [measure_compl₀ hE hfin,measure_univ,
    ENNReal.toReal_sub_of_le hp ENNReal.one_ne_top,ENNReal.toReal_one] at h1
  have h2 := ENNReal.toReal_mono hfin hc
  linarith
