-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.measurable_indicator_shiftRegion
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:48:09.147362+00:00
-- url     : https://prove2.me/submissions/f264c847-19da-49af-add7-ee0fb6b1eb8e

import Definitions.hex_c1.hex_f6.Def_SourceProof_c06e7c5484d0e8d23b1df1b4

import Definitions.hex_37.hex_99.Def_LevyStochCalc_Ito_CappedJumpSumMeasurable_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Increments read along a random vector known at the earlier stopping time

The increment between two ordered stopping times of an integrand built from a path translated by
a random vector known at the earlier time is supported on the region strictly after that time,
where the translation is already known: there the translated path is the path plus the cut-off
vector, which is measurable for the σ-algebra at the running time because the region is a
countable union of rectangles `{σ ≤ q} × (q, t]`. The increment is therefore progressively
measurable without any restriction on the range of the vector or on that of the stopping times.

## Main statements

* `LevyStochCalc.Brownian.Ito.measurable_indicator_shiftRegion` — a random vector known at a
  stopping time, cut to the times strictly after it and up to a horizon, is measurable for the
  σ-algebra at that horizon on the product with the time axis.
* `LevyStochCalc.Brownian.Ito.progressivelyMeasurable_stopped_sub_shift` — the increment between
  two ordered stopping times of an integrand read along a random vector known at the earlier one
  is progressively measurable.
* `LevyStochCalc.Brownian.Ito.measurable_uncurry_stopped_sub_shift` — that increment has
  measurable uncurrying.
* `LevyStochCalc.Ito.JumpFormula.progressivelyMeasurable_stopped_sub_cappedJumpSumAt` — the
  increment between consecutive capped arrival times of an integrand read along the capped
  left-limit jump sum is progressively measurable.
* `LevyStochCalc.Ito.JumpFormula.measurable_uncurry_stopped_sub_cappedJumpSumAt` — that
  increment has measurable uncurrying.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory

universe u v

section ShiftRegion

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {E : Type*} [MeasurableSpace E] [Zero E]
  {ℱ : Filtration ℝ mΩ} {σ : Ω → WithTop ℝ}

theorem _root_.solution (hσ : MeasureTheory.IsStoppingTime ℱ σ)
    {c : Ω → E} (hc : Measurable[hσ.measurableSpace] c) (t : ℝ) :
    Measurable[@Prod.instMeasurableSpace Ω ℝ (ℱ t) inferInstance]
      (Set.indicator {p : Ω × ℝ | σ p.1 < ((p.2 : ℝ) : WithTop ℝ) ∧ p.2 ≤ t}
        fun p => c p.1) := by
  first
  | exact Prove2MeSourceProof.h_c06e7c5484d0e8d23b1df1b4
  | apply Prove2MeSourceProof.h_c06e7c5484d0e8d23b1df1b4 <;> assumption

