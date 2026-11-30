-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.stoppedProcess_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:18:24.15321+00:00
-- url     : https://prove2.me/submissions/a9e1be61-3dc9-424e-a3b5-9e4799b73757

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Theorems.hex_75.hex_ef.Thm_Continuous_stoppedProcess
import Theorems.hex_aa.hex_46.Thm_IsCadlag_stoppedProcess
import Theorems.hex_45.hex_ae.Thm_IsRightContinuous_stoppedProcess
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
theorem solution (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (τ : Ω → WithTop ι) :
    stoppedProcess (V ●[B] X) τ = (V ●[B] stoppedProcess X τ) := by
  ext i ω
  rw [stoppedProcess]
  dsimp [ProbabilityTheory.SimpleProcess.integral]
  conv_rhs => rw [stoppedProcess_stoppedProcess]
  simp [stoppedProcess, WithTop.untopA_eq_untop]
