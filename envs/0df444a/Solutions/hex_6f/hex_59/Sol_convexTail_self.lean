-- Prove2me | solution 1 for convexTail_self
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:55:29.963493+00:00
-- url     : https://prove2.me/submissions/207ffcfb-02d9-42c5-bfb6-2bdf4b350531

import Definitions.hex_ea.hex_65.Def_SourceProof_213831d0d4b35a9c2c7c75ff
import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal


variable [AddCommGroup E] [Module ℝ E]

theorem solution (x : ℕ → E) : x ∈ convexTail x := by
  first
  | exact Prove2MeSourceProof.h_213831d0d4b35a9c2c7c75ff
  | apply Prove2MeSourceProof.h_213831d0d4b35a9c2c7c75ff <;> assumption
