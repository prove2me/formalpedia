-- Prove2me | solution 1 for ProbabilityTheory.measurable_edist_indicatorProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:28:33.39352+00:00
-- url     : https://prove2.me/submissions/abbba322-5ce2-4c09-af80-37a72ee5cb04

import Theorems.hex_fe.hex_fd.Thm_ProbabilityTheory_measurable_pair_indicatorProcess
import Theorems.hex_1b.hex_40.Thm_countable_denseCountable
import Theorems.hex_b1.hex_f4.Thm_dense_denseCountable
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



variable {A : Set Ω} [hE : Nonempty E]

theorem solution {T₁ T₂ : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X₁ : T₁ → Ω → E} {X₂ : T₂ → Ω → E}
    (hX₁ : ∀ t, Measurable (X₁ t)) (hX₂ : ∀ t, Measurable (X₂ t))
    (hX₁₂ : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X₁ i ω, X₂ j ω))
    {A₁ A₂ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (s : T₁) (t : T₂) :
    Measurable (fun ω ↦ edist (indicatorProcess X₁ A₁ s ω) (indicatorProcess X₂ A₂ t ω)) := by
  borelize (E × E)
  refine StronglyMeasurable.measurable ?_
  exact continuous_edist.stronglyMeasurable.comp_measurable
    (measurable_pair_indicatorProcess hX₁ hX₂ hX₁₂ hA₁ hA₂ s t)
