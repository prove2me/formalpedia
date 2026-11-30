-- Prove2me | solution 1 for ProbabilityTheory.measurePreserving_equiv_multivariateGaussian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:46:05.022558+00:00
-- url     : https://prove2.me/submissions/ce764340-535c-4ec2-b875-3e291bb6e067

import Definitions.hex_be.hex_d6.Def_SourceProof_9bcdb2d04a6b7ab1cd69041c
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

theorem solution (I : Finset ℝ≥0) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ)).symm
      (multivariateGaussian 0 (brownianCovMatrix I)) (gaussianProjectiveFamily I) := by
  first
  | exact Prove2MeSourceProof.h_9bcdb2d04a6b7ab1cd69041c
  | apply Prove2MeSourceProof.h_9bcdb2d04a6b7ab1cd69041c <;> assumption
