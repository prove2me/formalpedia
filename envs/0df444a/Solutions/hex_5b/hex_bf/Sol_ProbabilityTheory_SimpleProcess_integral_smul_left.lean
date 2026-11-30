-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.integral_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:17:54.538254+00:00
-- url     : https://prove2.me/submissions/ab5e300b-1554-4449-8fb0-cf482937d489

import Definitions.hex_0c.hex_c7.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F004
import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Theorems.hex_32.hex_03.Thm_MeasureTheory_stoppedProcess_of_eq_coe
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
section ToFun
end ToFun
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {B : E →L[ℝ] F →L[ℝ] G}
theorem solution (c : ℝ) (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    integral B (c • V) X = c • integral B V X := by
  ext; simp [ProbabilityTheory.SimpleProcess.integral, Finsupp.sum_smul_index', Finsupp.smul_sum, smul_sub]
