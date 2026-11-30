-- Prove2me | solution 1 for ProbabilityTheory.hasIndepIncrements_brownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:36:52.612505+00:00
-- url     : https://prove2.me/submissions/b265a91a-a435-479f-909a-c10a658124d0

import Definitions.hex_ac.hex_1f.Def_SourceProof_3845a5851d96579ed4e7c90a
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

theorem solution : HasIndepIncrements brownian gaussianLimit := by
  first
  | exact Prove2MeSourceProof.h_3845a5851d96579ed4e7c90a
  | apply Prove2MeSourceProof.h_3845a5851d96579ed4e7c90a <;> assumption
