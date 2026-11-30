-- Prove2me | solution 1 for integrable_stoppedValue_predictablePart_tauMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:02:46.745053+00:00
-- url     : https://prove2.me/submissions/82751f45-f752-455a-a3a7-53ae716a337c

import Definitions.hex_a9.hex_dd.Def_SourceProof_da6f5a17c1b646c01b83a446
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


theorem solution {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) (n : ℕ) (c : ℝ) :
    Integrable (stoppedValue (predictablePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P)
      (tauMesh S 𝓕 P n c)) P := by
  first
  | exact Prove2MeSourceProof.h_da6f5a17c1b646c01b83a446
  | apply Prove2MeSourceProof.h_da6f5a17c1b646c01b83a446 <;> assumption
