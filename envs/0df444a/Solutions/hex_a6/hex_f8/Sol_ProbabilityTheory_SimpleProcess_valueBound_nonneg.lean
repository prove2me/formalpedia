-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.valueBound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:42:34.223505+00:00
-- url     : https://prove2.me/submissions/e1a7dff8-98dc-4b2f-bc36-00f4c8fcf94f

import Definitions.hex_76.hex_e7.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F003


  
                                                     
                                                                   
                                 
  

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
theorem solution (V : SimpleProcess E 𝓕) : 0 ≤ V.valueBound := le_max_left _ _
