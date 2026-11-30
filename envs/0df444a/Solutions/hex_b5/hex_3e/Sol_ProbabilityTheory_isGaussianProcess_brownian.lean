-- Prove2me | solution 1 for ProbabilityTheory.isGaussianProcess_brownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:39:10.639839+00:00
-- url     : https://prove2.me/submissions/ef4ca921-8be4-4fa6-9955-caedfea6a7e5

import Definitions.hex_fc.hex_12.Def_SourceProof_41e5f79fb1647ccfbf308100
import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003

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

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

-- for blueprint

-- for blueprint

theorem solution : IsGaussianProcess brownian gaussianLimit := by
  first
  | exact Prove2MeSourceProof.h_41e5f79fb1647ccfbf308100
  | apply Prove2MeSourceProof.h_41e5f79fb1647ccfbf308100 <;> assumption
