-- Prove2me | solution 1 for predictablePart_eq_zero_of_martingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:11:09.221183+00:00
-- url     : https://prove2.me/submissions/84d460f4-f976-4385-85d2-a2e5692e8269

import Definitions.hex_0b.hex_67.Def_SourceProof_5699e7e22f7afd648a116366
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


theorem solution {ι Ω E : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω} {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} (hS : Martingale S 𝓕 P)
    (t : ι) :
    predictablePart S 𝓕 P t =ᵐ[P] 0 := by
  first
  | exact Prove2MeSourceProof.h_5699e7e22f7afd648a116366
  | apply Prove2MeSourceProof.h_5699e7e22f7afd648a116366 <;> assumption
