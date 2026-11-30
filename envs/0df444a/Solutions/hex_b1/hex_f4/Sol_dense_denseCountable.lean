-- Prove2me | solution 1 for dense_denseCountable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:55:46.468642+00:00
-- url     : https://prove2.me/submissions/84cc2d3a-2c60-47e7-adc3-15fda43c481a

import Definitions.hex_8c.hex_ba.Def_SourceProof_4996c5cbc260179acd81970e
import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# A dense countable subset of a second-countable topological space

-/

theorem solution {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] :
    Dense (denseCountable T) := by
  first
  | exact Prove2MeSourceProof.h_4996c5cbc260179acd81970e
  | apply Prove2MeSourceProof.h_4996c5cbc260179acd81970e <;> assumption
