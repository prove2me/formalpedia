-- Prove2me | solution 1 for ProbabilityTheory.LocalMono
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:30:26.088338+00:00
-- url     : https://prove2.me/submissions/ef0b0f5c-70e7-44fc-9771-210edee99731

import Definitions.hex_47.hex_a8.Def_SourceProof_d8529c721e1267e77b0c71e3
import Definitions.hex_f0.hex_e1.Def_BrownianMotion_StochasticIntegral_LocalMonad_F000

/-
Copyright (c) 2025 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/

/-! # The Local Monad on Stable Properties

-/


open MeasureTheory Filter CategoryTheory Filtration
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Zero E]
  [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ}


theorem solution (P : Measure Ω) {p q : StableCat E 𝓕} (h : p ⟶ q) (u : ι → Ω → E) :
    (Local P p).1 u ≤ (Local P q).1 u := by
  first
  | exact Prove2MeSourceProof.h_d8529c721e1267e77b0c71e3
  | apply Prove2MeSourceProof.h_d8529c721e1267e77b0c71e3 <;> assumption
