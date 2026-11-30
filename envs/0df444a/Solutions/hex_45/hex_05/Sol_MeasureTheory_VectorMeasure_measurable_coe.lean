-- Prove2me | solution 1 for MeasureTheory.VectorMeasure.measurable_coe
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:45:21.259223+00:00
-- url     : https://prove2.me/submissions/29e5ba6c-c63b-4b51-bb0f-362bab135b90

import Theorems.hex_6f.hex_cc.Thm_IsCadlag_comp_of_monotone_of_continuous
import Theorems.hex_bd.hex_b7.Thm_IsCadlag_finite_largeLeftJumpSet
import Theorems.hex_18.hex_a4.Thm_IsCadlag_leftJumpSet_eq_discontinuitySet
import Theorems.hex_35.hex_7c.Thm_IsCadlag_norm
import Theorems.hex_cd.hex_c6.Thm_IsCadlag_norm_sq
import Theorems.hex_6b.hex_6e.Thm_IsCadlag_not_accPt_largeLeftJumpSet_BM8fd8dc52
import Theorems.hex_f5.hex_81.Thm_IsRightContinuous_comp_of_monotone_of_continuous
import Theorems.hex_41.hex_72.Thm_MeasureTheory_StronglyAdapted_indexComap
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

theorem solution {s : Set ι} (hs : MeasurableSet s) :
    Measurable fun μ : VectorMeasure ι E => μ s := by
  borelize E
  exact Measurable.of_comap_le <| le_iSup₂ (f := fun (s : Set ι) (_ : MeasurableSet s) ↦
    (borel E).comap fun μ : VectorMeasure ι E => μ s) s hs
