-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.coe_add
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:18:26.524662+00:00
-- url     : https://prove2.me/submissions/579e75b3-7717-415f-902f-c74a2c0b1732

import Definitions.hex_0c.hex_c7.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F004
import Theorems.hex_3c.hex_54.Thm_ProbabilityTheory_SimpleProcess_apply_eq
open MeasureTheory Finset Filter ContinuousLinearMap
open scoped ENNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [mE : MeasurableSpace E]
variable [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
variable {𝓕 : Filtration ι mΩ}
attribute [local measurability]
  measurableSet_predictable_singleton_bot_prod
  measurableSet_predictable_Ioi_prod
  measurableSet_predictable_Ioc_prod
namespace ElementaryPredictableSet
end ElementaryPredictableSet
open ProbabilityTheory.SimpleProcess
section Module
end Module
theorem solution (V W : SimpleProcess E 𝓕) :
   ⇑(V + W) = ⇑V + ⇑W := by
  ext; simp [ProbabilityTheory.SimpleProcess.apply_eq, Set.indicator_add, Finsupp.sum_add_index]; abel
