-- Prove2me | solution 1 for edist_limUnder_const
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:00:38.143452+00:00
-- url     : https://prove2.me/submissions/9727013c-ce6b-449f-a697-86a62426ee00

import Definitions.hex_32.hex_7b.Def_SourceProof_2df325bd8d9ea20704f57c56
import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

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

theorem solution {T E : Type*} [PseudoEMetricSpace E] [Nonempty E]
    {c : E} {l : Filter T} [l.NeBot] :
    edist (limUnder l fun _ ↦ c) c = 0 := by
  first
  | exact Prove2MeSourceProof.h_2df325bd8d9ea20704f57c56
  | apply Prove2MeSourceProof.h_2df325bd8d9ea20704f57c56 <;> assumption
