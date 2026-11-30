-- Prove2me | solution 1 for ProbabilityTheory.isBrownianReal_brownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:39:10.245664+00:00
-- url     : https://prove2.me/submissions/fd437088-3f49-4410-9d7f-7defdddc1fd2

import Definitions.hex_e6.hex_67.Def_SourceProof_7be8f6c16d4e97d51082b39d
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

theorem solution : IsBrownianReal brownian gaussianLimit := by
  first
  | exact Prove2MeSourceProof.h_7be8f6c16d4e97d51082b39d
  | apply Prove2MeSourceProof.h_7be8f6c16d4e97d51082b39d <;> assumption
