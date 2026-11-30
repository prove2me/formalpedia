-- Prove2me | solution 1 for MeasureTheory.Martingale.integral_elementaryPredictableSet_indicator_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:26:00.959535+00:00
-- url     : https://prove2.me/submissions/dc766546-a9e4-4314-99ea-b45663596ef4

import Theorems.hex_74.hex_24.Thm_ProbabilityTheory_ElementaryPredictableSet_integral_integral_indicator_one
import Theorems.hex_3a.hex_88.Thm_ProbabilityTheory_IsRealQuasimartingale_measurable
import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Definitions.hex_dc.hex_da.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F008
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Notation

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Real quasimartingales -/


open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Almost-sure regularity along countable time sets -/

-- todo: to be superceded by a more general `IsQuasimartingale`

/-! ### Martingales and submartingales are quasimartingales -/


theorem solution
    [SigmaFiniteFiltration μ 𝓕] (hX : Martingale X 𝓕 μ) (S : ElementaryPredictableSet 𝓕) (t : ι) :
    μ[(S.indicator (1 : ℝ) ● X) t] = 0 := by
  rw [ElementaryPredictableSet.integral_integral_indicator_one hX.integrable]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases le_or_gt p.1 t with hpt | hpt
  · have hA : MeasurableSet[𝓕 (min p.1 t)] (S.set p) := by
      rw [min_eq_left hpt]
      exact S.measurableSet_set p hp
    rw [integral_sub (hX.integrable _).integrableOn (hX.integrable _).integrableOn, sub_eq_zero]
    exact (hX.setIntegral_eq (min_le_min_right t (S.le_of_mem_I p hp)) hA).symm
  · simp [min_eq_right hpt.le, min_eq_right (hpt.le.trans (S.le_of_mem_I p hp))]
