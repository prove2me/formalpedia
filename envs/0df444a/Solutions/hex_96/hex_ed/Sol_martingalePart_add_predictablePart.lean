-- Prove2me | solution 1 for martingalePart_add_predictablePart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:23:03.927697+00:00
-- url     : https://prove2.me/submissions/fa85633e-70d1-42f8-af35-045262d34717

import Definitions.hex_87.hex_34.Def_SourceProof_7b7cb58b870901c9e01879a6
import Definitions.hex_cf.hex_0e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F006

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
    (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    martingalePart S 𝓕 P + predictablePart S 𝓕 P = S := by
  first
  | exact Prove2MeSourceProof.h_7b7cb58b870901c9e01879a6
  | apply Prove2MeSourceProof.h_7b7cb58b870901c9e01879a6 <;> assumption
