-- Prove2me | solution 1 for MeasureTheory.AEStronglyAdapted.prodMk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:51:21.677054+00:00
-- url     : https://prove2.me/submissions/8f3635ae-a213-4ce7-8da1-3acccdae349c

import Definitions.hex_76.hex_4a.Def_SourceProof_f0ff60d97c6ae6f1255693d9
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

theorem solution {F : Type*} [TopologicalSpace F] {Y : ι → Ω → F}
    (hX : AEStronglyAdapted X 𝓕 P) (hY : AEStronglyAdapted Y 𝓕 P) :
    AEStronglyAdapted (fun t ω ↦ (X t ω, Y t ω)) 𝓕 P := by
  first
  | exact Prove2MeSourceProof.h_f0ff60d97c6ae6f1255693d9
  | apply Prove2MeSourceProof.h_f0ff60d97c6ae6f1255693d9 <;> assumption
