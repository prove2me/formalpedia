-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.SimplePredictable.appendInterval_simpleIntegral
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:24:45.840461+00:00
-- url     : https://prove2.me/submissions/1ec799e3-6162-4290-a3a9-78b6774942e6

import Definitions.hex_7c.hex_67.Def_SourceProof_c5a0aac77ea3887770fece7e

import Definitions.hex_8f.hex_de.Def_LevyStochCalc_Brownian_SimplePredictableRefineAppend_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Zero-extension of a simple predictable to a larger horizon

Appending one interval carrying the coefficient `0`
(`SimplePredictable.appendInterval`) turns a `SimplePredictable Ω T` into a
`SimplePredictable Ω T'` on a larger horizon with the same `eval`, the same
simple integral and the same adaptedness, so that two approximants on different
horizons can be compared on a common endpoint.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution     {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (W : LevyStochCalc.Brownian.BrownianMotion P)
    {T : ℝ} (H : SimplePredictable Ω T) {T' : ℝ}
    (hlt : H.partition (Fin.last H.N) < T') (t : ℝ) (ω : Ω) :
    simpleIntegral W (H.appendInterval hlt) t ω = simpleIntegral W H t ω := by
  first
  | exact Prove2MeSourceProof.h_c5a0aac77ea3887770fece7e
  | apply Prove2MeSourceProof.h_c5a0aac77ea3887770fece7e <;> assumption

