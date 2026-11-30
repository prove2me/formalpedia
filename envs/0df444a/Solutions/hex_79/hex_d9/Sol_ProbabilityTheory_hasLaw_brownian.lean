-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_brownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:37:03.757105+00:00
-- url     : https://prove2.me/submissions/975bc47e-4250-4432-a14c-8688d20d315e

import Definitions.hex_16.hex_ca.Def_SourceProof_84010917a1d157d861e40588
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

theorem solution : HasLaw (fun ω ↦ (brownian · ω)) gaussianLimit gaussianLimit := by
  first
  | exact Prove2MeSourceProof.h_84010917a1d157d861e40588
  | apply Prove2MeSourceProof.h_84010917a1d157d861e40588 <;> assumption
