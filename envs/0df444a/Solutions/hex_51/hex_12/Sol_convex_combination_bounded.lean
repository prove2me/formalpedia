-- Prove2me | solution 1 for convex_combination_bounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:55:29.345059+00:00
-- url     : https://prove2.me/submissions/94203cb1-6ef7-4e06-9375-3b235ba68198

import Definitions.hex_3d.hex_4b.Def_SourceProof_c2fef1774abeb13d84f99ef7
import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000
import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem solution {x : ℕ → E}
    {w : ℕ → StdSimplex ℝ ℕ} {M : ℝ} (hx : ∀ n, ‖x n‖ ≤ M) (n : ℕ) :
    ‖(w n).weights.sum (fun i wi ↦ wi • x i)‖ ≤ M := by
  first
  | exact Prove2MeSourceProof.h_c2fef1774abeb13d84f99ef7
  | apply Prove2MeSourceProof.h_c2fef1774abeb13d84f99ef7 <;> assumption
