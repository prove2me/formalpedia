-- Prove2me | solution 1 for tauMesh_le_top
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:15:59.591473+00:00
-- url     : https://prove2.me/submissions/0a001f08-693b-467b-98af-ced1adc3ecb9

import Definitions.hex_51.hex_c3.Def_SourceProof_dfb42d07b6dd6c4e8d9cabfa
import Definitions.hex_85.hex_1e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F009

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

theorem solution {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
    [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) (c : ℝ) (ω : Ω) :
    tauMesh S 𝓕 P n c ω ≤ (⊤ : mesh ι n) := by
  first
  | exact Prove2MeSourceProof.h_dfb42d07b6dd6c4e8d9cabfa
  | apply Prove2MeSourceProof.h_dfb42d07b6dd6c4e8d9cabfa <;> assumption
