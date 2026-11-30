-- Prove2me | solution 1 for martingale_martingalePart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:07:07.151672+00:00
-- url     : https://prove2.me/submissions/c35bc415-c76b-4f90-a020-96e8784b2a18

import Definitions.hex_25.hex_d4.Def_SourceProof_f6713407c90c83c3d6514aeb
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


theorem solution {ι Ω E : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] [OrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} {P : Measure Ω}
    [SigmaFiniteFiltration P 𝓕] (hS_adapted : StronglyAdapted 𝓕 S)
    (hS_int : ∀ t, Integrable (S t) P) :
    Martingale (martingalePart S 𝓕 P) 𝓕 P := by
  first
  | exact Prove2MeSourceProof.h_f6713407c90c83c3d6514aeb
  | apply Prove2MeSourceProof.h_f6713407c90c83c3d6514aeb <;> assumption
