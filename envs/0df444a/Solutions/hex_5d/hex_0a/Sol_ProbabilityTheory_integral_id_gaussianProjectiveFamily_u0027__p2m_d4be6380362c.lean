-- Prove2me | solution 1 for ProbabilityTheory.integral_id_gaussianProjectiveFamily_u0027__p2m_d4be6380362c
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:44:30.933267+00:00
-- url     : https://prove2.me/submissions/82b21806-b4ec-4f6f-aa8e-1fad1f5fde11

import Definitions.hex_b9.hex_4d.Def_BrownianMotion_Gaussian_ProjectiveLimit_F001
import Mathlib.Tactic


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

theorem _root_.solution (I : Finset ℝ≥0) :
    ∫ x, id x ∂(gaussianProjectiveFamily I) = 0  := by
  unfold gaussianProjectiveFamily
  have e : ((MeasurableEquiv.toLp 2 (I → ℝ)).symm : EuclideanSpace ℝ I → (I → ℝ)) = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ) : EuclideanSpace ℝ I → (I → ℝ)) := rfl
  rw [e, integral_map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).continuous.measurable.aemeasurable
    aestronglyMeasurable_id]
  simp only [id_eq]
  rw [ContinuousLinearEquiv.integral_comp_comm]
  simp


