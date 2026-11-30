-- Prove2me | solution 1 for ProbabilityTheory.isStoppingTime_ae_const
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:43:13.585287+00:00
-- url     : https://prove2.me/submissions/44dc63d7-687e-4f35-9eab-d024d4aee756

import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000
import Theorems.hex_1a.hex_8a.Thm_MeasureTheory_Filtration_IsComplete_measurableSet_of_ae_eq
import Theorems.hex_f1.hex_c1.Thm_MeasureTheory_IsStronglyPredictable_const


  
                                                     
                                                                   
                                  
  

open MeasureTheory Filter Filtration
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section LinearOrder

variable [LinearOrder ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

end LinearOrder

section ConditionallyCompleteLinearOrderBot

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

section

variable [SecondCountableTopology ι] [IsFiniteMeasure P] [NoMaxOrder ι] [Zero E]

end

end ConditionallyCompleteLinearOrderBot

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}

omit [OrderBot ι] in
theorem solution [𝓕.IsComplete P] (τ : Ω → WithTop ι) (c : WithTop ι)
    (hτ : τ =ᵐ[P] Function.const _ c) :
    IsStoppingTime 𝓕 τ := by
  intro i
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
      (t := {ω : Ω | c ≤ (i : WithTop ι)})
  · by_cases h : c ≤ (i : WithTop ι) <;> simp [h]
  · filter_upwards [hτ] with ω hω
    apply propext
    change (τ ω ≤ (i : WithTop ι)) ↔ c ≤ (i : WithTop ι)
    rw [hω, Function.const_apply]
