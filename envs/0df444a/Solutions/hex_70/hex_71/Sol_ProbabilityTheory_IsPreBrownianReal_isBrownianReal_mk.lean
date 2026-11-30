-- Prove2me | solution 1 for ProbabilityTheory.IsPreBrownianReal.isBrownianReal_mk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:26:23.786529+00:00
-- url     : https://prove2.me/submissions/ce1996e4-0b59-4096-919e-7e16da0ff229

import Definitions.hex_62.hex_54.Def_SourceProof_61f65f04a2b49a80876eeb1e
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

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal


variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

theorem solution (h : IsPreBrownianReal X P) :
    IsBrownianReal (h.mk X) P := by
  first
  | exact Prove2MeSourceProof.h_61f65f04a2b49a80876eeb1e
  | apply Prove2MeSourceProof.h_61f65f04a2b49a80876eeb1e <;> assumption
