-- Prove2me | solution 1 for ProbabilityTheory.isSymm_covarianceBilin
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T14:17:36.974596+00:00
-- url     : https://prove2.me/submissions/302a91e8-7637-49dd-a2c8-ff171cda3fb3

import Mathlib

open MeasureTheory InnerProductSpace NormedSpace WithLp
open scoped ENNReal NNReal Matrix

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

set_option autoImplicit false

theorem solution :
    LinearMap.BilinForm.IsSymm (covarianceBilin μ).toBilinForm := by
  refine ⟨fun x y => ?_⟩
  exact ProbabilityTheory.covarianceBilin_comm x y

