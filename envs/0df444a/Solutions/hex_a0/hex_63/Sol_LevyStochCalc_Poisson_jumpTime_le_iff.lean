-- Prove2me | solution 1 for LevyStochCalc.Poisson.jumpTime_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:38:16.742213+00:00
-- url     : https://prove2.me/submissions/e8394f7e-0c7b-4262-8985-61c7275dd414

import Definitions.hex_73.hex_ef.Def_SourceProof_89951611d96c791ecb431bce

import Definitions.hex_cb.hex_d2.Def_LevyStochCalc_Poisson_JumpTimes_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Arrival times of a Poisson random measure on a mark set

`arrivalCount N A t ω` is the number of points of a Poisson random measure `N` whose time lies in
`(0, t]` and whose mark lies in `A`. It is monotone in the time, measurable for every filtration
for which `N` is a Poisson random measure, and right-continuous at every time from which it stays
finite. The `i`-th arrival time `jumpTime N A i` is the first nonnegative time at which the count
reaches `i`, and `⊤` when the count never reaches `i`; it is a stopping time for the
right-continuous filtration `ℱ₊`, and for `ℱ` itself when the counting process is everywhere
finite. Over a window on which the count is finite only finitely many arrival times occur, and
they carry a strictly monotone enumeration.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

section MarkCount

variable (N : PoissonRandomMeasure P ν) (A : Set E)

end MarkCount

section JumpTime

variable (N : PoissonRandomMeasure P ν) (A : Set E)

theorem _root_.solution (hA : MeasurableSet A) {i : ℕ} {t : ℝ} (ht : 0 ≤ t) {ω : Ω}
    (hfin : arrivalCount N A (t + 1) ω ≠ ⊤) :
    jumpTime N A i ω ≤ (t : WithTop ℝ) ↔ (i : ℝ≥0∞) ≤ arrivalCount N A t ω := by
  first
  | exact Prove2MeSourceProof.h_89951611d96c791ecb431bce
  | apply Prove2MeSourceProof.h_89951611d96c791ecb431bce <;> assumption

