-- Prove2me | solution 1 for ProbabilityTheory.posSemidef_covMatrix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:46:49.239445+00:00
-- url     : https://prove2.me/submissions/4cf64e5b-6b41-4432-aa90-4de6fbb57135

import Theorems.hex_a8.hex_1c.Thm_LinearMap_BilinForm_isPosSemidef_iff_posSemidef_toMatrix
import Theorems.hex_01.hex_f4.Thm_ProbabilityTheory_covMatrix_map
import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covariance matrix

-/


open MeasureTheory InnerProductSpace NormedSpace WithLp
open scoped ENNReal NNReal Matrix

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

variable [FiniteDimensional ℝ E]

theorem solution : (covMatrix μ).PosSemidef := by
  rw [covMatrix, ← LinearMap.BilinForm.isPosSemidef_iff_posSemidef_toMatrix]
  exact isPosSemidef_covarianceBilin
