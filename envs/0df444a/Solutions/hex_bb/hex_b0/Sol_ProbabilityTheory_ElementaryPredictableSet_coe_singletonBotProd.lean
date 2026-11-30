-- Prove2me | solution 1 for ProbabilityTheory.ElementaryPredictableSet.coe_singletonBotProd
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:24:58.220251+00:00
-- url     : https://prove2.me/submissions/73b431b9-613c-4643-b8a7-45d457392e03

import Definitions.hex_e9.hex_15.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F000_BM8fd8dc52


/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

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

open ProbabilityTheory.ElementaryPredictableSet
theorem solution {B₀ : Set Ω} (hB₀ : MeasurableSet[𝓕 ⊥] B₀) :
    ↑(singletonBotProd hB₀) = {(⊥ : ι)} ×ˢ B₀ := by
  simp [toSet, singletonBotProd]
