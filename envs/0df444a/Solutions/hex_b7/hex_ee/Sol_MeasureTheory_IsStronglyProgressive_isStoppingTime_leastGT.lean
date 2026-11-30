-- Prove2me | solution 1 for MeasureTheory.IsStronglyProgressive.isStoppingTime_leastGT
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:09:53.072557+00:00
-- url     : https://prove2.me/submissions/3e4fbe99-c4d9-4b21-9cb3-761ee105ba07

import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003
import Theorems.hex_2e.hex_b3.Thm_MeasureTheory_IsStronglyProgressive_isStoppingTime_hittingAfter
open Filter
open scoped ENNReal NNReal Topology
open MeasureTheory
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
section Debut
end Debut
theorem solution [MeasurableSpace ι]
    [ConditionallyCompleteLinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [PolishSpace ι] [BorelSpace ι]
    {β : Type*} [LinearOrder β] [TopologicalSpace β] [ClosedIicTopology β]
    [MeasurableSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β]
    (P : Measure Ω) [SFinite P] {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X : ι → Ω → β} (hX : IsStronglyProgressive 𝓕 X) (r : β) :
    IsStoppingTime 𝓕 (leastGT X r) :=
  hX.isStoppingTime_hittingAfter P measurableSet_Ioi _
