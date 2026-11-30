-- Prove2me | solution 1 for ProbabilityTheory.isProjectiveMeasureFamily_gaussianProjectiveFamily
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:40:45.406054+00:00
-- url     : https://prove2.me/submissions/4e6dd7cb-5f5b-4d17-8c71-04534ce6930e

import Definitions.hex_64.hex_ec.Def_SourceProof_582738e17a9391d521e60efa
import Definitions.hex_b9.hex_4d.Def_BrownianMotion_Gaussian_ProjectiveLimit_F001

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
    IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) gaussianProjectiveFamily := by
  first
  | exact Prove2MeSourceProof.h_582738e17a9391d521e60efa
  | apply Prove2MeSourceProof.h_582738e17a9391d521e60efa <;> assumption
