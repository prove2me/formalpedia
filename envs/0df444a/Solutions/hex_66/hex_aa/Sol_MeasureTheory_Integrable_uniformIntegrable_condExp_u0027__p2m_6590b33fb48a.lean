-- Prove2me | solution 1 for MeasureTheory.Integrable.uniformIntegrable_condExp_u0027__p2m_6590b33fb48a
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:21:44.39734+00:00
-- url     : https://prove2.me/submissions/7d1db480-85d9-4ab9-8dab-e8a27e7894e8

import Definitions.hex_4e.hex_ce.Def_SourceProof_6590b33fb48a289d6d950619
import Definitions.hex_20.hex_9c.Def_BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Jensen's inequality for conditional expectations
-/


open MeasureTheory Filter ENNReal
open scoped NNReal

open MeasureTheory

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {s : Set E} {f : Ω → E} {φ : E → ℝ}

variable [IsFiniteMeasure μ]

set_option backward.isDefEq.respectTransparency false in

theorem solution {ι : Type*} {g : Ω → E}
    (hint : Integrable g μ) {ℱ : ι → MeasurableSpace Ω} (hℱ : ∀ i, ℱ i ≤ mΩ) :
    UniformIntegrable (fun i => μ[g|ℱ i]) 1 μ := by
  first
  | exact Prove2MeSourceProof.h_6590b33fb48a289d6d950619
  | apply Prove2MeSourceProof.h_6590b33fb48a289d6d950619 <;> assumption
