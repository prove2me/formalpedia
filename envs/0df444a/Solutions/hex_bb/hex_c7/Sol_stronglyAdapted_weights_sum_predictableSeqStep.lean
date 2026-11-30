-- Prove2me | solution 1 for stronglyAdapted_weights_sum_predictableSeqStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:15:46.808167+00:00
-- url     : https://prove2.me/submissions/4c6f83f2-9c5a-4b4b-8014-ad88dd47959d

import Definitions.hex_a6.hex_31.Def_SourceProof_b8bb6148b1184f9027650362
import Definitions.hex_9c.hex_81.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F012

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

section UniformIntegrability

end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.


theorem solution {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (S : ι → Ω → ℝ)
    (𝓕 : Filtration ι mΩ) (w : ℕ →₀ ℝ) :
    StronglyAdapted 𝓕 (w.sum fun m r ↦ r • predictableSeqStep P S 𝓕 m) := by
  first
  | exact Prove2MeSourceProof.h_b8bb6148b1184f9027650362
  | apply Prove2MeSourceProof.h_b8bb6148b1184f9027650362 <;> assumption
