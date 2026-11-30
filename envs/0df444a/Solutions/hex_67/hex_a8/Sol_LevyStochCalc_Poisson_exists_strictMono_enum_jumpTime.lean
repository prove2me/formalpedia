-- Prove2me | solution 1 for LevyStochCalc.Poisson.exists_strictMono_enum_jumpTime
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:38:12.507273+00:00
-- url     : https://prove2.me/submissions/f12b01f9-2d2a-44a4-b8ec-41a17f755756

import Definitions.hex_54.hex_60.Def_SourceProof_e47911331b088187d1ff7470

import Definitions.hex_66.hex_3f.Def_LevyStochCalc_Poisson_JumpTimes_F002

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

end JumpTime

section Finiteness

variable (N : PoissonRandomMeasure P ν) (A : Set E)

theorem _root_.solution (hA : MeasurableSet A) {T : ℝ} (hT : 0 ≤ T) {ω : Ω}
    (hfin : arrivalCount N A (T + 1) ω ≠ ⊤) :
    ∃ (k : ℕ) (e : Fin k → ℝ), StrictMono e ∧
      Set.range e = {s : ℝ | ∃ i : ℕ, jumpTime N A i ω = (s : WithTop ℝ) ∧ s ≤ T} := by
  first
  | exact Prove2MeSourceProof.h_e47911331b088187d1ff7470
  | apply Prove2MeSourceProof.h_e47911331b088187d1ff7470 <;> assumption

