-- Prove2me | solution 1 for Monotone.le_rightLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:24:49.703119+00:00
-- url     : https://prove2.me/submissions/ba80680a-e5be-4639-982d-f36a358fcb3b

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_1b.hex_d9.Thm_Monotone_leftLimWithin_le


/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

open Set Filter

open Topology

section

variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

end

open Function

open Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf
theorem solution (h : x ≤ y) : f x ≤ rightLimWithin f s y :=
  hf.dual.leftLimWithin_le h
