-- Prove2me | solution 1 for MeasureTheory.Continuous.comp_aestronglyAdapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:51:30.328199+00:00
-- url     : https://prove2.me/submissions/b11ae565-0027-4eb5-a12d-be1a75d13038

import Definitions.hex_2b.hex_fc.Def_SourceProof_13743e9e268034eea6f30441
import Definitions.hex_a9.hex_fe.Def_BrownianMotion_Auxiliary_Adapted_F000



open Filter Set TopologicalSpace Function MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace β]

variable [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [PseudoMetrizableSpace β] {X : ι → Ω → β}
  {τ : Ω → WithTop ι} {n : ι}



variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {P : Measure Ω} [TopologicalSpace E]

theorem solution {F : Type*} [TopologicalSpace F] {g : E → F}
    (hg : Continuous g) (hX : AEStronglyAdapted X 𝓕 P) :
    AEStronglyAdapted (fun t ↦ g ∘ (X t)) 𝓕 P := by
  first
  | exact Prove2MeSourceProof.h_13743e9e268034eea6f30441
  | apply Prove2MeSourceProof.h_13743e9e268034eea6f30441 <;> assumption
