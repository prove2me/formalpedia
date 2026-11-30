-- Prove2me | solution 1 for ProbabilityTheory.ClassD.neg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:21:20.228843+00:00
-- url     : https://prove2.me/submissions/6355e861-a7e1-4fff-bdf1-86850815b2f8

import Definitions.hex_5e.hex_ea.Def_SourceProof_f4652ac6dd29785d5fbbfce3
import Definitions.hex_86.hex_b9.Def_BrownianMotion_StochasticIntegral_ClassD_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Locally integrable, class D, class DL

-/


open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

end MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}



variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]

theorem solution {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} (hX : ClassD X 𝓕 P) :
    ClassD (-X) 𝓕 P := by
  first
  | exact Prove2MeSourceProof.h_f4652ac6dd29785d5fbbfce3
  | apply Prove2MeSourceProof.h_f4652ac6dd29785d5fbbfce3 <;> assumption
