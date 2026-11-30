-- Prove2me | solution 1 for MeasureTheory.VectorMeasure.measurable_of_measurable_coe
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:55:56.120722+00:00
-- url     : https://prove2.me/submissions/44a01223-28d9-4078-b1ce-ca916e550f96

import Theorems.hex_6f.hex_cc.Thm_IsCadlag_comp_of_monotone_of_continuous
import Theorems.hex_bd.hex_b7.Thm_IsCadlag_finite_largeLeftJumpSet
import Theorems.hex_18.hex_a4.Thm_IsCadlag_leftJumpSet_eq_discontinuitySet
import Theorems.hex_35.hex_7c.Thm_IsCadlag_norm
import Theorems.hex_cd.hex_c6.Thm_IsCadlag_norm_sq
import Theorems.hex_6b.hex_6e.Thm_IsCadlag_not_accPt_largeLeftJumpSet_BM8fd8dc52
import Theorems.hex_f5.hex_81.Thm_IsRightContinuous_comp_of_monotone_of_continuous
import Theorems.hex_41.hex_72.Thm_MeasureTheory_StronglyAdapted_indexComap
import Theorems.hex_45.hex_05.Thm_MeasureTheory_VectorMeasure_measurable_coe
import Definitions.hex_b6.hex_98.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F003

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-! # The Keneral Associated with a Process

-/


open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal

variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}

section StieltjesKernel

variable [OrderTopology ι] [DenselyOrdered ι]

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι] [SecondCountableTopology ι]

end StieltjesKernel

open MeasureTheory.VectorMeasure

variable {ι : Type*} [MeasurableSpace ι]
variable [AddCommMonoid E] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

theorem solution {f : Ω → VectorMeasure ι E}
    (h : ∀ (s : Set ι), MeasurableSet s → Measurable fun ω => f ω s) :
    Measurable f := by
  refine Measurable.of_le_map <| iSup₂_le fun s hs => MeasurableSpace.comap_le_iff_le_map.2 ?_
  rw [MeasurableSpace.map_comp]
  borelize E
  exact h s hs
