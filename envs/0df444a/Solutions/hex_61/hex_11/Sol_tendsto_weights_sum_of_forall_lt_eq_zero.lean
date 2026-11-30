-- Prove2me | solution 1 for tendsto_weights_sum_of_forall_lt_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:38:38.988163+00:00
-- url     : https://prove2.me/submissions/24d3dfed-13e1-4415-8d72-112c80302e00

import Theorems.hex_d0.hex_4c.Thm_Convexity_coeFn_sum_smul
import Theorems.hex_e9.hex_be.Thm_Convexity_eLpNorm_weights_sum_le
import Theorems.hex_d5.hex_03.Thm_Convexity_iConvexComb_sum_smul
import Theorems.hex_f6.hex_fa.Thm_Convexity_iteratedComb_congr
import Theorems.hex_4f.hex_00.Thm_Convexity_iteratedComb_weights_eq_zero
import Theorems.hex_89.hex_11.Thm_Convexity_sourceELpNorm_of_aestronglyMeasurable
import Theorems.hex_5d.hex_e7.Thm_Tendsto_convexTail
import Theorems.hex_6f.hex_59.Thm_convexTail_self
import Theorems.hex_ff.hex_0d.Thm_weights_sum_mem_convexTail
import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000
import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.UniformSpace.Cauchy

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

theorem solution {x : ℕ → E} {xlim : E}
    (hx : Tendsto x atTop (𝓝 xlim)) {w : ℕ → StdSimplex ℝ ℕ}
    (hw : ∀ n, ∀ m < n, (w n).weights m = 0) :
    Tendsto (fun n ↦ (w n).weights.sum fun m r ↦ r • x m) atTop (𝓝 xlim) :=
  Tendsto_convexTail hx _ (weights_sum_mem_convexTail (convexTail_self x) hw)
-- todo: check measurability hypothesis/conclusion
