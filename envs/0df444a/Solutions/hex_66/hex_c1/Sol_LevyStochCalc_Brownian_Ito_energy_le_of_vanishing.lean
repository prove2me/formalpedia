-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.energy_le_of_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:33:42.302502+00:00
-- url     : https://prove2.me/submissions/a58e713f-b96e-4d27-9f1b-3264da3fe032

import Definitions.hex_bb.hex_cf.Def_SourceProof_6afbd3f9a4aa317ea9c9ba3c

import Definitions.hex_2e.hex_58.Def_LevyStochCalc_Brownian_ItoIntegrandComplete_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Completeness of the admissible integrands on a horizon

The energy of an integrand over `[0, T]` is the square of its `L²`-seminorm for the product of
the sample measure with Lebesgue measure on the horizon. A sequence of integrands that is Cauchy
for that energy therefore has an `L²`-limit, and the pointwise `limsup` of an almost everywhere
convergent subsequence is a representative of that limit which is again progressively measurable.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in

theorem _root_.solution {H : Ω → ℝ → ℝ} {T : ℝ}
    (hz : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → H ω s = 0) (T' : ℝ) :
    energy P T' H ≤ energy P T H := by
  first
  | exact Prove2MeSourceProof.h_6afbd3f9a4aa317ea9c9ba3c
  | apply Prove2MeSourceProof.h_6afbd3f9a4aa317ea9c9ba3c <;> assumption

