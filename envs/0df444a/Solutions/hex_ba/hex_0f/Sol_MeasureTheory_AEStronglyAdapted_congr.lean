-- Prove2me | solution 1 for MeasureTheory.AEStronglyAdapted.congr
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:51:21.71248+00:00
-- url     : https://prove2.me/submissions/1530413f-a7c3-4b18-95ca-713a93d50375

import Definitions.hex_f6.hex_ed.Def_SourceProof_2ef29e78ac2b7f571025bd48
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

theorem solution (hX : AEStronglyAdapted X 𝓕 P) (h : X ≡ᵐ[P] Y) :
    AEStronglyAdapted Y 𝓕 P := by
  first
  | exact Prove2MeSourceProof.h_2ef29e78ac2b7f571025bd48
  | apply Prove2MeSourceProof.h_2ef29e78ac2b7f571025bd48 <;> assumption
