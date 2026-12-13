-- Prove2me | solution 2 for top_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:26.621973+00:00
-- url     : https://prove2.me/submissions/47567988-78c8-4575-a9be-4a1ca4aa0b22

import Mathlib
import Definitions.hex_65.hex_9f.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F004

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology
theorem solution (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] (n : ℕ) : (⊤ : mesh ι n) =
    (⊤ : ι) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
