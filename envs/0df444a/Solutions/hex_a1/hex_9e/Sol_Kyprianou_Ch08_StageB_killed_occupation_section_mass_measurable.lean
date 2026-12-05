-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.killed_occupation_section_mass_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:57:57.429094+00:00
-- url     : https://prove2.me/submissions/4dec9764-e0b9-4efb-b834-36bba6498462

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (V : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (b : ℝ)
    (hV : Measurable (Function.uncurry V)) (hτ : Measurable τ) :
    Measurable (fun t : ℝ≥0 => P {w | (t : WithTop ℝ≥0) < τ w ∧ b ≤ V t w}) := by
  let E : Set (ℝ≥0 × Ω) := {z | (z.1 : WithTop ℝ≥0) < τ z.2 ∧ b ≤ V z.1 z.2}
  have hE : MeasurableSet E :=
    (measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) (hτ.comp measurable_snd)).inter
      (measurableSet_le measurable_const hV)
  exact measurable_measure_prodMk_left_finite (ν := P) hE
