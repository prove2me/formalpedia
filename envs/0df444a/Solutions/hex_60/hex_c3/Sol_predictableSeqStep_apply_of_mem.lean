-- Prove2me | solution 1 for predictableSeqStep_apply_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:12:04.026183+00:00
-- url     : https://prove2.me/submissions/6d3f5037-9cb2-49f2-b481-1942359a290a

import Definitions.hex_9b.hex_ff.Def_SourceProof_c2b2a17a622d31abc2f1ba99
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
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {n : ℕ} {t : ι}
    {u : mesh ι n} (ht : t ∈ meshPredIoc n u) :
    predictableSeqStep P S 𝓕 n t
      = predictablePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P u := by
  first
  | exact Prove2MeSourceProof.h_c2b2a17a622d31abc2f1ba99
  | apply Prove2MeSourceProof.h_c2b2a17a622d31abc2f1ba99 <;> assumption
