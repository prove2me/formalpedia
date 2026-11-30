-- Prove2me | solution 1 for L2.posSemidef_interMatrix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:48:59.034671+00:00
-- url     : https://prove2.me/submissions/7439dcfe-1d1e-4c88-9fe9-26803b5971b5

import Definitions.hex_9c.hex_18.Def_SourceProof_2c00f679e2a1f5e8a22e6560
import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52
import Definitions.hex_25.hex_9d.Def_BrownianMotion_Auxiliary_MeasureTheory_F001_BM8fd8dc52
import Definitions.hex_7d.hex_6d.Def_BrownianMotion_P2MCompat_Mathlib_MeasureTheory_Constructions_KolmogorovExtension_F001
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.NNReal.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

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

open L2

variable {ι : Type*} [Finite ι]
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/- In an `L2` space, the matrix of intersections of pairs of sets is positive semi-definite. -/

theorem solution {μ : Measure α} {v : ι → (Set α)}
    (hv₁ : ∀ j, MeasurableSet (v j)) (hv₂ : ∀ j, μ (v j) ≠ ∞ := by finiteness) :
    Matrix.PosSemidef (Matrix.of fun i j : ι ↦ μ.real (v i ∩ v j)) := by
  first
  | exact Prove2MeSourceProof.h_2c00f679e2a1f5e8a22e6560
  | apply Prove2MeSourceProof.h_2c00f679e2a1f5e8a22e6560 <;> assumption
