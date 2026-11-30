-- Prove2me | solution 1 for ProbabilityTheory.Locally.rightContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:41:06.002397+00:00
-- url     : https://prove2.me/submissions/bd8a14af-1f60-483a-bb9d-f3c0c1a92986

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000
import Theorems.hex_06.hex_5f.Thm_ProbabilityTheory_Locally_ae


  
                                                     
                                                                   
                                  
  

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

variable [TopologicalSpace E]
theorem solution
    (hX : Locally (fun X ↦ ∀ ω, IsRightContinuous (X · ω)) 𝓕 X P) :
    ∀ᵐ ω ∂P, IsRightContinuous (X · ω) := by
  refine Locally.ae (fun X i ↦ ContinuousWithinAt X (Set.Ioi i) i) (fun X Y i hXY ↦ ?_) hX
  refine EventuallyEq.congr_continuousWithinAt ?_ ?_
  · rw [eventuallyEq_nhdsWithin_iff]
    obtain ⟨k, hik, hk⟩ := hXY
    filter_upwards [eventually_lt_nhds hik] with j hjk _
    exact hk j hjk
  · obtain ⟨k, hik, hk⟩ := hXY
    exact hk i hik
