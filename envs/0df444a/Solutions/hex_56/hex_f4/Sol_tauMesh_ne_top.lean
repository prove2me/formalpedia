-- Prove2me | solution 1 for tauMesh_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:48:19.394053+00:00
-- url     : https://prove2.me/submissions/277ce9e6-b77f-4cdf-a1bf-414aac6baae1

import Definitions.hex_35.hex_a3.Def_SourceProof_14fd48e30f2be301cd6835f7

import Definitions.hex_ba.hex_00.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F010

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

section Estimate

section equation5

end equation5

end Estimate

@[simp]
theorem solution {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
    [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) (c : ℝ) (ω : Ω) :
    tauMesh S 𝓕 P n c ω ≠ ⊤ := by
  first
  | exact Prove2MeSourceProof.h_14fd48e30f2be301cd6835f7
  | apply Prove2MeSourceProof.h_14fd48e30f2be301cd6835f7 <;> assumption

