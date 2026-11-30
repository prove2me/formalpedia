-- Prove2me | solution 1 for TendstoUniformly_convexTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:20:02.8075+00:00
-- url     : https://prove2.me/submissions/6fc339cd-9158-4e49-876c-f583254356cb

import Definitions.hex_89.hex_77.Def_SourceProof_c16f195a539d7f403c9d10cf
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

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

omit [CompleteSpace E] in
theorem solution {x : ℕ → E} {xlim : E} (hx : Tendsto x atTop (𝓝 xlim)) :
  TendstoUniformly (fun (n : ℕ) (y : convexTail x) ↦ (y.val) n) (fun _ ↦ xlim) atTop := by
  first
  | exact Prove2MeSourceProof.h_c16f195a539d7f403c9d10cf
  | apply Prove2MeSourceProof.h_c16f195a539d7f403c9d10cf <;> assumption
