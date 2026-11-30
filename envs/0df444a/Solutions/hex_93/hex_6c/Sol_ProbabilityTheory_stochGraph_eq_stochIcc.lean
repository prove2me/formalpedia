-- Prove2me | solution 1 for ProbabilityTheory.stochGraph_eq_stochIcc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:45:55.197446+00:00
-- url     : https://prove2.me/submissions/7dea8934-7b81-474c-a305-7098498a30e5

import Definitions.hex_81.hex_5e.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F000
open MeasureTheory Set
open ProbabilityTheory
variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
theorem solution [PartialOrder ι] (σ : Ω → WithTop ι) :
    stochGraph σ = stochIcc σ σ := by
  ext ⟨t, ω⟩
  exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ h.2.antisymm h.1⟩
