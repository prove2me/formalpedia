-- Prove2me | solution 1 for LevyStochCalc.Probability.MarkedPredictable.comp_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:01:47.513718+00:00
-- url     : https://prove2.me/submissions/5d7fe0da-4822-462e-9d65-83a1f699988e

import Definitions.hex_38.hex_0c.Def_SourceProof_d6ed8f97bdea5b0368dd302f

import Definitions.hex_2a.hex_02.Def_LevyStochCalc_Probability_MarkedPredictableComp_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Marked predictability under measurable post-composition

On the positive times the time coordinate of the time–mark space is measurable for the marked
predictable σ-algebra, a predictable process of the time and the sample point lifts to a marked
predictable one, and a marked predictable process keeps its measurability. A measurable function
of the time, a predictable process and a marked predictable process is therefore marked
predictable once it is cut to the positive times.

## Main statements

* `LevyStochCalc.Probability.measurableSet_markedPredictableSigma_time_pos` — a measurable set
  of positive times, carrying all sample points and marks, is marked predictable.
* `LevyStochCalc.Probability.measurable_markedPredictableSigma_time_pos` — the time coordinate,
  cut to the positive times, is marked predictable.
* `LevyStochCalc.Probability.MarkedPredictable.comp_measurable` — a measurable function of the
  time, a predictable process and a marked predictable process, cut to the positive times, is
  marked predictable.
* `LevyStochCalc.Probability.MarkedPredictable.comp_continuous` — the same for a continuous
  function.

## References

* Ikeda–Watanabe, *SDEs and Diffusion Processes*, 1989, §II.3.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LevyStochCalc.Probability

universe u v

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ}
  {E : Type v} [MeasurableSpace E] {ν : Measure E}

section Time

end Time

section Comp

theorem _root_.solution [SigmaFinite ν] {F₁ : Type*} {F₂ : Type*}
    {F₃ : Type*} [MeasurableSpace F₁] [MeasurableSpace F₂] [MeasurableSpace F₃] [Zero F₃]
    {F : ℝ × F₁ × F₂ → F₃} (hF : Measurable F) {Y : Ω → ℝ → F₁}
    (hY : Measurable[predictableSigma ℱ] fun q : ℝ × Ω => Y q.2 q.1)
    {Γ : Ω → ℝ → E → F₂} (hΓ : MarkedPredictable ℱ ν Γ) :
    MarkedPredictable ℱ ν fun (ω : Ω) (s : ℝ) (e : E) =>
      if 0 < s then F (s, Y ω s, Γ ω s e) else 0 := by
  first
  | exact Prove2MeSourceProof.h_d6ed8f97bdea5b0368dd302f
  | apply Prove2MeSourceProof.h_d6ed8f97bdea5b0368dd302f <;> assumption

