-- Prove2me | solution 1 for predictablePart_add
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:11:05.569187+00:00
-- url     : https://prove2.me/submissions/9c4b3d27-83b6-41a4-81c8-a8c72849c5a2

import Definitions.hex_21.hex_8e.Def_SourceProof_30ac162034f9a2cf10779b52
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
    [CompleteSpace E] {P : Measure Ω} {S₁ S₂ : ι → Ω → E} (𝓕 : Filtration ι mΩ)
    (hS₁ : ∀ t, Integrable (S₁ t) P) (hS₂ : ∀ t, Integrable (S₂ t) P) (t : ι) :
    predictablePart (S₁ + S₂) 𝓕 P t =ᵐ[P] predictablePart S₁ 𝓕 P t + predictablePart S₂ 𝓕 P t := by
  first
  | exact Prove2MeSourceProof.h_30ac162034f9a2cf10779b52
  | apply Prove2MeSourceProof.h_30ac162034f9a2cf10779b52 <;> assumption
