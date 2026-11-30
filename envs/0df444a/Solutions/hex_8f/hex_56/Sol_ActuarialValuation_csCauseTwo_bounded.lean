-- Prove2me | solution 1 for ActuarialValuation.csCauseTwo_bounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-12T12:15:48.845545+00:00
-- url     : https://prove2.me/submissions/b6a502de-26f1-4454-812b-51ffe7fe1066

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_f7.hex_92.Def_actuarial_csCauseTwo

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open ActuarialValuation MeasureTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (U V Z : Ω → ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] :
    csCauseTwo μ U V Z ≤ 1 := by
  unfold csCauseTwo
  calc
    μ {ω | V ω < U ω ∧ V ω < Z ω} ≤ μ Set.univ :=
      measure_mono (Set.subset_univ _)
    _ = 1 := by simp
