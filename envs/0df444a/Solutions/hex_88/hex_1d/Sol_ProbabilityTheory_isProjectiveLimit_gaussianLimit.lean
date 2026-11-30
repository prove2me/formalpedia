-- Prove2me | solution 1 for ProbabilityTheory.isProjectiveLimit_gaussianLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:40:33.855903+00:00
-- url     : https://prove2.me/submissions/a0c97fb1-bbff-4cee-85fa-08d4d5ce1233

import Definitions.hex_9f.hex_d5.Def_SourceProof_3f6e57824cf3325d3e2b1f28
import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pre-Brownian motion as a projective limit

-/


open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

namespace L2

variable {ι : Type*} [Finite ι]
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/- In an `L2` space, the matrix of intersections of pairs of sets is positive semi-definite. -/

end L2

open ProbabilityTheory

variable {ι : Type*} {d : ℕ}

variable [DecidableEq ι]

theorem solution :
    IsProjectiveLimit gaussianLimit gaussianProjectiveFamily := by
  first
  | exact Prove2MeSourceProof.h_3f6e57824cf3325d3e2b1f28
  | apply Prove2MeSourceProof.h_3f6e57824cf3325d3e2b1f28 <;> assumption
