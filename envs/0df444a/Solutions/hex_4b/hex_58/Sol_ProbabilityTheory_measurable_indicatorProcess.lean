-- Prove2me | solution 1 for ProbabilityTheory.measurable_indicatorProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:27:33.26551+00:00
-- url     : https://prove2.me/submissions/6bb33a59-e886-46ff-809b-6566b3ee4ddb

import Theorems.hex_3e.hex_fc.Thm_ProbabilityTheory_indicatorProcess_apply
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

theorem solution [MeasurableSpace E] {A : Set Ω}
    (hA : MeasurableSet A) (hX : ∀ t, Measurable (X t)) (t : T) :
    Measurable (indicatorProcess X A t) :=
  Measurable.ite (hA) (hX t) measurable_const
