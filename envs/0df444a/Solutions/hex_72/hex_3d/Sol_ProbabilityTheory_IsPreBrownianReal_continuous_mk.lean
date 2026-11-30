-- Prove2me | solution 1 for ProbabilityTheory.IsPreBrownianReal.continuous_mk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:26:10.418788+00:00
-- url     : https://prove2.me/submissions/a7f85923-6a8b-41f6-b933-4c9fcd99a810

import Definitions.hex_46.hex_02.Def_SourceProof_1f87fd336491d2cdcdfcc218
import Definitions.hex_13.hex_83.Def_BrownianMotion_Gaussian_BrownianMotion_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/


open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

open ProbabilityTheory


variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

theorem solution (h : IsPreBrownianReal X P) (ω : Ω) :
    Continuous (h.mk X · ω) := by
  first
  | exact Prove2MeSourceProof.h_1f87fd336491d2cdcdfcc218
  | apply Prove2MeSourceProof.h_1f87fd336491d2cdcdfcc218 <;> assumption
