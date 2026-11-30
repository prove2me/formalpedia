-- Prove2me | solution 1 for tendsto_eLpNorm_weights_sum_martingaleSeqStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:16:01.897884+00:00
-- url     : https://prove2.me/submissions/e0277e64-dd83-4305-b62b-19c9054a6811

import Definitions.hex_33.hex_aa.Def_SourceProof_04e4554c9082a4b4a6868b7c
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
section StepProcesses

end StepProcesses

-- Convergence of convex combinations of the step processes, for generic weights.


variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {a : ℕ → StdSimplex ℝ ℕ} {M : Ω → ℝ}


theorem solution (hs : Submartingale S 𝓕 P)
    (hM : Integrable M P)
    (ha : Tendsto (fun n ↦ eLpNorm
      ((a n).weights.sum (fun m r ↦ r • martingaleSeqTop S 𝓕 P m) - M) 1 P) atTop (𝓝 0))
    (t : ι) :
    Tendsto (fun n ↦ eLpNorm
      (((a n).weights.sum fun m r ↦ r • martingaleSeqStep P S 𝓕 m) t - P[M | 𝓕 t]) 1 P)
      atTop (𝓝 0) := by
  first
  | exact Prove2MeSourceProof.h_04e4554c9082a4b4a6868b7c
  | apply Prove2MeSourceProof.h_04e4554c9082a4b4a6868b7c <;> assumption
