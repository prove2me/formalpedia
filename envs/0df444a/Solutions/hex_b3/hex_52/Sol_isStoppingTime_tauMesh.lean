-- Prove2me | solution 1 for isStoppingTime_tauMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:03:00.725697+00:00
-- url     : https://prove2.me/submissions/b3374205-d8e0-45c7-8b22-619804d9584d

import Definitions.hex_ba.hex_e5.Def_SourceProof_a96b4a811dd32214c795ee24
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
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) (c : ℝ) :
    IsStoppingTime (meshFiltration 𝓕 n) (tauMesh S 𝓕 P n c) := by
  first
  | exact Prove2MeSourceProof.h_a96b4a811dd32214c795ee24
  | apply Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 <;> assumption
