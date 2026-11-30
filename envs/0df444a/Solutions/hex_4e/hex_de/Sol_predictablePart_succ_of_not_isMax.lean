-- Prove2me | solution 1 for predictablePart_succ_of_not_isMax
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:11:09.166829+00:00
-- url     : https://prove2.me/submissions/a8c52083-59cd-4e06-8800-5154d8affb99

import Definitions.hex_a6.hex_71.Def_SourceProof_691c3ea80b6e83c0bb9a74fd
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


theorem solution {ι Ω E : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) {j : ι}
    (hj : ¬ IsMax j) :
    predictablePart S 𝓕 P (succ j) = predictablePart S 𝓕 P j + P[S (succ j) - S j | 𝓕 j] := by
  first
  | exact Prove2MeSourceProof.h_691c3ea80b6e83c0bb9a74fd
  | apply Prove2MeSourceProof.h_691c3ea80b6e83c0bb9a74fd <;> assumption
