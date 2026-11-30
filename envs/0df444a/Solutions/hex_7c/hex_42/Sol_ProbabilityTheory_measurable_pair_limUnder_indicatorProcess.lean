-- Prove2me | solution 1 for ProbabilityTheory.measurable_pair_limUnder_indicatorProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:45:57.268498+00:00
-- url     : https://prove2.me/submissions/4ee896b0-f76b-49d0-988a-d9a79f2f7fc6

import Definitions.hex_02.hex_90.Def_SourceProof_0367a22c25d7f92fc9fc5645
import Definitions.hex_74.hex_0f.Def_BrownianMotion_Continuity_LimitModification_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
#

-/


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → E} {c : ℝ≥0∞}
  {U : Set T}

section IndicatorProcess

variable {A : Set Ω} [hE : Nonempty E]

end IndicatorProcess

variable [PseudoEMetricSpace E] [hE : Nonempty E]
  [TopologicalSpace T] [SecondCountableTopology T]

theorem solution
    {T : Type*} [PseudoEMetricSpace T] [SecondCountableTopology T]
    [MeasurableSpace E] [BorelSpace E]
    {X X' : T → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (hX_pair : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X i ω, X' j ω))
    {A₁ A₂ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (s t : T)
    (h_tendsto₁ : ∀ ω ∈ A₁, ∃ c, Tendsto (fun t' : denseCountable T ↦ X t' ω)
      (comap Subtype.val (𝓝 s)) (𝓝 c))
    (h_tendsto₂ : ∀ ω ∈ A₂, ∃ c, Tendsto (fun t' : denseCountable T ↦ X' t' ω)
      (comap Subtype.val (𝓝 t)) (𝓝 c)) :
    Measurable[_, borel (E × E)] fun ω ↦
      (limUnder (comap Subtype.val (𝓝 s)) fun t' : denseCountable T ↦ indicatorProcess X A₁ t' ω,
        limUnder (comap Subtype.val (𝓝 t))
          fun t' : denseCountable T ↦ indicatorProcess X' A₂ t' ω) := by
  first
  | exact Prove2MeSourceProof.h_0367a22c25d7f92fc9fc5645
  | apply Prove2MeSourceProof.h_0367a22c25d7f92fc9fc5645 <;> assumption
