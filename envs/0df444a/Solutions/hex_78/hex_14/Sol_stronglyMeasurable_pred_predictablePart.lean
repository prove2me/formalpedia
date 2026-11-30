-- Prove2me | solution 1 for stronglyMeasurable_pred_predictablePart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:15:44.918345+00:00
-- url     : https://prove2.me/submissions/174a2b60-e811-4814-85ee-9ac3187bf5ee

import Definitions.hex_39.hex_01.Def_SourceProof_8e09e76348950661b1695e45
import Definitions.hex_ef.hex_b4.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F005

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


theorem solution {ι Ω E : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [PredOrder ι] [SuccOrder ι] {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) (t : ι) :
    StronglyMeasurable[𝓕 (pred t)] (predictablePart S 𝓕 P t) := by
  first
  | exact Prove2MeSourceProof.h_8e09e76348950661b1695e45
  | apply Prove2MeSourceProof.h_8e09e76348950661b1695e45 <;> assumption
