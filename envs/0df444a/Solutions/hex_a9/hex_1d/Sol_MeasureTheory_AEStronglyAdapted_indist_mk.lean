-- Prove2me | solution 1 for MeasureTheory.AEStronglyAdapted.indist_mk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:51:21.670309+00:00
-- url     : https://prove2.me/submissions/8d0ebfce-9620-425d-93e2-0979a475b55d

import Definitions.hex_28.hex_96.Def_SourceProof_cace896c8f9ffd98da2bd786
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
    X ≡ᵐ[P] hX.mk X := by
  first
  | exact Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786
  | apply Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786 <;> assumption
