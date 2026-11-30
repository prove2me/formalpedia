-- Prove2me | solution 1 for ProbabilityTheory.IsStable.locally_of_isPreLocalizingSequence_u0027__p2m_2f3e29ba0685
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:30:26.626525+00:00
-- url     : https://prove2.me/submissions/dc65ca66-d4fc-4d70-858f-0e281f9103b8

import Definitions.hex_da.hex_12.Def_SourceProof_2f3e29ba0685cd3b9366aa56
import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Kexing Ying
-/

/-! # Localizing sequences of stopping times

-/


open MeasureTheory Filter Filtration
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section LinearOrder

variable [LinearOrder ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

end LinearOrder



/-! The lemmas of this section with a name ending in `'` are versions of the Mathlib lemmas of the
same name without the hypothesis `DenselyOrdered ι`. They use `IsStoppingTime.biInf'`. -/

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}


theorem solution
    [Zero E] [FirstCountableTopology ι] {τ : ℕ → Ω → WithTop ι}
    (hp : IsStable 𝓕 p) [IsRightContinuous 𝓕] (hτ : IsPreLocalizingSequence 𝓕 τ P)
    (hpτ : ∀ n, p (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n))) :
    Locally p 𝓕 X P := by
  first
  | exact Prove2MeSourceProof.h_2f3e29ba0685cd3b9366aa56
  | apply Prove2MeSourceProof.h_2f3e29ba0685cd3b9366aa56 <;> assumption
