-- Prove2me | solution 1 for stronglyAdapted_predictablePart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:12:26.514867+00:00
-- url     : https://prove2.me/submissions/5a87e7da-9e13-497b-96ca-4566c581cda8

import Definitions.hex_86.hex_68.Def_SourceProof_739bb07317d4d6ea42efbc63
import Definitions.hex_ef.hex_b4.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F005

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh


theorem solution {ι Ω E : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    StronglyAdapted 𝓕 (predictablePart S 𝓕 P) := by
  first
  | exact Prove2MeSourceProof.h_739bb07317d4d6ea42efbc63
  | apply Prove2MeSourceProof.h_739bb07317d4d6ea42efbc63 <;> assumption
