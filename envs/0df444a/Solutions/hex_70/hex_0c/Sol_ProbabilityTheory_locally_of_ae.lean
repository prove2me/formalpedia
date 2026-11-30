-- Prove2me | solution 1 for ProbabilityTheory.locally_of_ae
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:06:06.757518+00:00
-- url     : https://prove2.me/submissions/a13961cf-333c-48fe-9908-a3173dc7aabd

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000
import Theorems.hex_56.hex_eb.Thm_ProbabilityTheory_isLocalizingSequence_localizingSequenceOfProp
open MeasureTheory Filter
open scoped ENNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
section LinearOrder
variable [Zero E] [TopologicalSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}
end LinearOrder
variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [Zero E] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}
open Classical in
theorem solution [𝓕.IsComplete P] {p : (ι → E) → Prop} (hpX : ∀ᵐ ω ∂P, p (X · ω))
    (hp₀ : p (0 : ι → E)) :
    Locally (fun X ↦ ∀ ω, p (X · ω)) 𝓕 X P := by
  refine ⟨_, isLocalizingSequence_localizingSequenceOfProp hpX, fun _ ω ↦ ?_⟩
  by_cases hω : p (X · ω)
  · convert hω using 2
    rw [stoppedProcess_eq_of_le, Set.indicator_of_mem]
    · simp [LocalizingSequenceOfProp, if_pos hω]
    · simp [LocalizingSequenceOfProp, if_pos hω]
  · convert hp₀ using 2
    rw [stoppedProcess_eq_of_ge, Set.indicator_of_notMem]
    · rfl
    · simp [LocalizingSequenceOfProp, if_neg hω]
    · simp [LocalizingSequenceOfProp, if_neg hω]
