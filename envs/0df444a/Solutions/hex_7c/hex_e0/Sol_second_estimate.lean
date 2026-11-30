-- Prove2me | solution 1 for second_estimate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:12:14.338992+00:00
-- url     : https://prove2.me/submissions/0b9f4ef6-157a-4acf-ad39-47bf8e93edd3

import Definitions.hex_3f.hex_38.Def_SourceProof_291ffc8ca7ef0bcf3d562dcf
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
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ} (hstop : S ⊤ =ᶠ[ae P] 0)
    (𝓕 : Filtration ι mΩ) (n : ℕ) [SigmaFiniteFiltration P 𝓕] {c : ℝ} (hc : 0 ≤ c)
    (hs : Submartingale S 𝓕 P) :
    c / 2 * P.real {ω | tauMesh S 𝓕 P n c ω < (⊤ : mesh ι n)} ≤
      - ∫ ω in {ω | tauMesh S 𝓕 P n (c / 2) ω < (⊤ : mesh ι n)},
        stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P n (c / 2)) ω ∂P := by
  first
  | exact Prove2MeSourceProof.h_291ffc8ca7ef0bcf3d562dcf
  | apply Prove2MeSourceProof.h_291ffc8ca7ef0bcf3d562dcf <;> assumption
