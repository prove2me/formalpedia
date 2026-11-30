-- Prove2me | solution 1 for exists_strictMono_ae_tendsto_weights_sum_predictableSeqStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:01:28.471501+00:00
-- url     : https://prove2.me/submissions/a766372b-559a-477e-a258-93e0ca2957a2

import Definitions.hex_0d.hex_75.Def_SourceProof_a18f891f6ef19852e7e890b9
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

variable [IsFiniteMeasure P]


theorem solution (hs : Submartingale S 𝓕 P)
    (hM : Integrable M P) (ha0 : ∀ n, ∀ m < n, (a n).weights m = 0)
    (ha : Tendsto (fun n ↦ eLpNorm
      ((a n).weights.sum (fun m r ↦ r • martingaleSeqTop S 𝓕 P m) - M) 1 P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ t ∈ denseSet ι,
      Tendsto (fun n ↦ ((a (φ n)).weights.sum fun m r ↦ r • predictableSeqStep P S 𝓕 m) t ω)
        atTop (𝓝 (S t ω - P[M | 𝓕 t] ω)) := by
  first
  | exact Prove2MeSourceProof.h_a18f891f6ef19852e7e890b9
  | apply Prove2MeSourceProof.h_a18f891f6ef19852e7e890b9 <;> assumption
