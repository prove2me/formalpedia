-- Prove2me | solution 1 for ProbabilityTheory.IsLimitOfIndicator.measurable_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:25:19.829386+00:00
-- url     : https://prove2.me/submissions/e9f4c6f3-982e-4dd8-9c07-78b768e9a06f

import Definitions.hex_82.hex_88.Def_SourceProof_dfed2a2c41cef06acf5bb665_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52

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

theorem solution [MeasurableSpace E] [BorelSpace E] {Y X : T → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hY : IsLimitOfIndicator Y X P U) (t : T) :
    Measurable (Y t) := by
  first
  | exact Prove2MeSourceProof.h_dfed2a2c41cef06acf5bb665
  | apply Prove2MeSourceProof.h_dfed2a2c41cef06acf5bb665 <;> assumption
