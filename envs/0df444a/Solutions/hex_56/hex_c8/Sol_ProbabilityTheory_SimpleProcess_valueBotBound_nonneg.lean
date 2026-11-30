-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.valueBotBound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:42:34.208041+00:00
-- url     : https://prove2.me/submissions/d287cdac-a3b0-4b12-b5a2-17b153c2103d

import Definitions.hex_84.hex_bb.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F002


  
                                                     
                                                                   
                                 
  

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
theorem solution (V : SimpleProcess E 𝓕) : 0 ≤ V.valueBotBound := le_max_left _ _
