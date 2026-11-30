-- Prove2me | solution 1 for MeasureTheory.AEStronglyAdapted.stronglyAdapted_mk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:51:30.349222+00:00
-- url     : https://prove2.me/submissions/2fea131e-ec76-48f6-892f-59aa4cb5a952

import Definitions.hex_81.hex_1c.Def_SourceProof_6f5bd25fe6a966c2fcd1ab5b
import Definitions.hex_ea.hex_57.Def_BrownianMotion_Auxiliary_Adapted_F001



open Filter Set TopologicalSpace Function MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace β]

variable [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [PseudoMetrizableSpace β] {X : ι → Ω → β}
  {τ : Ω → WithTop ι} {n : ι}



variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {P : Measure Ω} [TopologicalSpace E]

theorem solution (hX : AEStronglyAdapted X 𝓕 P) :
    StronglyAdapted 𝓕 (hX.mk X) := by
  first
  | exact Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b
  | apply Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b <;> assumption
