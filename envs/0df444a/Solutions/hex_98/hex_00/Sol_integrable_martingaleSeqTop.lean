-- Prove2me | solution 1 for integrable_martingaleSeqTop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:02:39.780072+00:00
-- url     : https://prove2.me/submissions/0e259721-86fb-40c4-ba89-c000ae79a43b

import Definitions.hex_68.hex_50.Def_SourceProof_774e9213b0ebab5a64842ece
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
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : ι → Ω → E} (𝓕 : Filtration ι mΩ) (hS : Integrable (S ⊤) P) (n : ℕ) :
    Integrable (martingaleSeqTop S 𝓕 P n) P := by
  first
  | exact Prove2MeSourceProof.h_774e9213b0ebab5a64842ece
  | apply Prove2MeSourceProof.h_774e9213b0ebab5a64842ece <;> assumption
