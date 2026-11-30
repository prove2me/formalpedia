-- Prove2me | solution 1 for BoundedVariationOn.measurable_vectorMeasure_of_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:12:54.069275+00:00
-- url     : https://prove2.me/submissions/d86d2b17-c96a-43b6-81f4-c4ffde0cb3c7

import Definitions.hex_b6.hex_98.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F003
import Theorems.hex_d0.hex_60.Thm_BoundedVariationOn_measurable_vectorMeasure_of_stronglyMeasurable
open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal
variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}
open BoundedVariationOn
variable [OrderTopology ι] [DenselyOrdered ι] [MeasurableSpace ι] [BorelSpace ι]
   [CompactIccSpace ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
theorem solution [SecondCountableTopology E]
    (hY : ∀ i, Measurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    Measurable fun ω => (hvar ω).vectorMeasure :=
  measurable_vectorMeasure_of_stronglyMeasurable (fun i ↦ (hY i).stronglyMeasurable) hvar
