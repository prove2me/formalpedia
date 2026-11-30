-- Prove2me | solution 1 for Tendsto_convexTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:30:43.052552+00:00
-- url     : https://prove2.me/submissions/fe53fbf4-ef36-4d7c-81d2-1c2e67cf7305

import Theorems.hex_d0.hex_4c.Thm_Convexity_coeFn_sum_smul
import Theorems.hex_e9.hex_be.Thm_Convexity_eLpNorm_weights_sum_le
import Theorems.hex_d5.hex_03.Thm_Convexity_iConvexComb_sum_smul
import Theorems.hex_f6.hex_fa.Thm_Convexity_iteratedComb_congr
import Theorems.hex_4f.hex_00.Thm_Convexity_iteratedComb_weights_eq_zero
import Theorems.hex_89.hex_11.Thm_Convexity_sourceELpNorm_of_aestronglyMeasurable
import Theorems.hex_b4.hex_a1.Thm_TendstoUniformly_convexTail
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
    ∀ y ∈ convexTail x, Tendsto y atTop (𝓝 xlim) := by
  intro y hy
  exact TendstoUniformly.tendsto_at (TendstoUniformly_convexTail hx) ⟨y, hy⟩
-- todo: check measurability hypothesis/conclusion
