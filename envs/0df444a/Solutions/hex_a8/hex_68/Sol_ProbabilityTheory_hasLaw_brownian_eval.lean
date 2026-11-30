-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_brownian_eval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:37:03.812171+00:00
-- url     : https://prove2.me/submissions/67c87821-ff9a-427a-be6c-42e123a6bc99

import Definitions.hex_71.hex_fc.Def_SourceProof_bb8be8dabfc382aa11dd0543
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

theorem solution {t : ℝ≥0} :
    HasLaw (brownian t) (gaussianReal 0 t) gaussianLimit := by
  first
  | exact Prove2MeSourceProof.h_bb8be8dabfc382aa11dd0543
  | apply Prove2MeSourceProof.h_bb8be8dabfc382aa11dd0543 <;> assumption
