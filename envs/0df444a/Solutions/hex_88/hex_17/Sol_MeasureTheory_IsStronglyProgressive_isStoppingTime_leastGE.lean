-- Prove2me | solution 1 for MeasureTheory.IsStronglyProgressive.isStoppingTime_leastGE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:09:53.417289+00:00
-- url     : https://prove2.me/submissions/03b5c3f0-47d1-4e7f-9c4d-08a6b7447067

import Definitions.hex_f8.hex_82.Def_BrownianMotion_Choquet_Capacity_F001
import Definitions.hex_f7.hex_09.Def_BrownianMotion_Choquet_Capacity_F002
import Definitions.hex_bd.hex_5a.Def_BrownianMotion_Choquet_Capacity_F003
import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Martingale.BorelCantelli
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
    {β : Type*} [Preorder β] [TopologicalSpace β] [ClosedIciTopology β]
    [MeasurableSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β]
    (P : Measure Ω) [SFinite P] {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X : ι → Ω → β} (hX : IsStronglyProgressive 𝓕 X) (r : β) :
    IsStoppingTime 𝓕 (leastGE X r) :=
  hX.isStoppingTime_hittingAfter P measurableSet_Ici _
