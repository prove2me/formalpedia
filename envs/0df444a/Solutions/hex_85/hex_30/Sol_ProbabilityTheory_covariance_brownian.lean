-- Prove2me | solution 1 for ProbabilityTheory.covariance_brownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:33:16.493945+00:00
-- url     : https://prove2.me/submissions/fcdb555f-f40e-40eb-b6fc-14f3ea2de5f1

import Definitions.hex_cd.hex_71.Def_SourceProof_51aca6dd1e52e83edc140068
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

theorem solution (s t : ℝ≥0) : cov[brownian s, brownian t; gaussianLimit] = min s t := by
  first
  | exact Prove2MeSourceProof.h_51aca6dd1e52e83edc140068
  | apply Prove2MeSourceProof.h_51aca6dd1e52e83edc140068 <;> assumption
