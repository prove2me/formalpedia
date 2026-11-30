-- Prove2me | solution 1 for MeasureTheory.StronglyAdapted.prodMk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:05:33.001053+00:00
-- url     : https://prove2.me/submissions/4db8aa48-2e06-49df-8838-4692ec630d10

import Definitions.hex_2c.hex_93.Def_SourceProof_3f925df6adb80ca92f5e6a56
import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.Probability.Process.Adapted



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
    (hX : StronglyAdapted 𝓕 X) (hY : StronglyAdapted 𝓕 Y) :
    StronglyAdapted 𝓕 (fun t ω ↦ (X t ω, Y t ω)) := by
  first
  | exact Prove2MeSourceProof.h_3f925df6adb80ca92f5e6a56
  | apply Prove2MeSourceProof.h_3f925df6adb80ca92f5e6a56 <;> assumption
