-- Prove2me | solution 1 for LevyStochCalc.Poisson.isStoppingTime_jumpTime_of_complete
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:38:08.190936+00:00
-- url     : https://prove2.me/submissions/87f78007-ee2e-480c-a553-77d56a34bd76

import Definitions.hex_8b.hex_ff.Def_SourceProof_fd667ca169170e4cdeb4bb71

import Definitions.hex_cb.hex_d2.Def_LevyStochCalc_Poisson_JumpTimes_F001
import Definitions.hex_66.hex_3f.Def_LevyStochCalc_Poisson_JumpTimes_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Arrival times as stopping times for a filtration containing the null sets

For a filtration whose time-zero σ-algebra contains the `P`-null sets, the arrival times
`jumpTime N A i` of a Poisson random measure `N` in a mark set `A` of finite intensity are
stopping times for the filtration itself: the counting process is almost surely finite at every
time, and the exceptional set is absorbed by the null sets of the time-zero σ-algebra. This
avoids both the pathwise finiteness hypothesis of `isStoppingTime_jumpTime` and the passage to
the right-continuous filtration in `isStoppingTime_jumpTime_rightCont`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

variable (N : PoissonRandomMeasure P ν) (A : Set E)

theorem _root_.solution {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    (hℱ : IsPoissonFiltration N ℱ) (hA : MeasurableSet A) (hAν : ν A ≠ ⊤)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (i : ℕ) :
    IsStoppingTime ℱ (jumpTime N A i) := by
  first
  | exact Prove2MeSourceProof.h_fd667ca169170e4cdeb4bb71
  | apply Prove2MeSourceProof.h_fd667ca169170e4cdeb4bb71 <;> assumption

