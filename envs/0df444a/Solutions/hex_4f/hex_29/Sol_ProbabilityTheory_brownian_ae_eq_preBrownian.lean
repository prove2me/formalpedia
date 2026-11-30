-- Prove2me | solution 1 for ProbabilityTheory.brownian_ae_eq_preBrownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:31:26.109623+00:00
-- url     : https://prove2.me/submissions/4885ca5e-f229-481f-9e20-fd0d8eda98ae

import Definitions.hex_5c.hex_92.Def_SourceProof_0f29aaba239ef0a7ac7e7510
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

theorem solution (t : ℝ≥0) :
    brownian t =ᵐ[gaussianLimit] preBrownian t := by
  first
  | exact Prove2MeSourceProof.h_0f29aaba239ef0a7ac7e7510
  | apply Prove2MeSourceProof.h_0f29aaba239ef0a7ac7e7510 <;> assumption
