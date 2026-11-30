-- Prove2me | solution 1 for martingaleSeqTop_eq_self_of_martingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:06:55.872898+00:00
-- url     : https://prove2.me/submissions/95f03d0c-2214-4c93-add1-e6cb029e60eb

import Definitions.hex_d2.hex_7d.Def_SourceProof_e2af92456c4a25abb131798a
import Definitions.hex_ca.hex_f7.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F008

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


theorem solution {ι Ω E : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} (hS : Martingale S 𝓕 P)
    (n : ℕ) :
    martingaleSeqTop S 𝓕 P n =ᵐ[P] S ⊤ := by
  first
  | exact Prove2MeSourceProof.h_e2af92456c4a25abb131798a
  | apply Prove2MeSourceProof.h_e2af92456c4a25abb131798a <;> assumption
