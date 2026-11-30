-- Prove2me | solution 1 for ProbabilityTheory.ClassD.add
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:21:19.631907+00:00
-- url     : https://prove2.me/submissions/d6c70a2a-3623-4b47-86a9-5c351dba7a21

import Definitions.hex_0c.hex_30.Def_SourceProof_4bd5dde08e9d9418b03b1c4b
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

theorem solution {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E}
    (hX : ClassD X 𝓕 P) (hY : ClassD Y 𝓕 P) :
    ClassD (X + Y) 𝓕 P := by
  first
  | exact Prove2MeSourceProof.h_4bd5dde08e9d9418b03b1c4b
  | apply Prove2MeSourceProof.h_4bd5dde08e9d9418b03b1c4b <;> assumption
