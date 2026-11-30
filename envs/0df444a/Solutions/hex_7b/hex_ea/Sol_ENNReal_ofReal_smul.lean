-- Prove2me | solution 1 for ENNReal.ofReal_smul
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:16:54.929631+00:00
-- url     : https://prove2.me/submissions/9fc7c215-69ad-40e8-8554-6a10702bf0c8

import Theorems.hex_6f.hex_cc.Thm_IsCadlag_comp_of_monotone_of_continuous
import Theorems.hex_bd.hex_b7.Thm_IsCadlag_finite_largeLeftJumpSet
import Theorems.hex_18.hex_a4.Thm_IsCadlag_leftJumpSet_eq_discontinuitySet
import Theorems.hex_35.hex_7c.Thm_IsCadlag_norm
import Theorems.hex_cd.hex_c6.Thm_IsCadlag_norm_sq
import Theorems.hex_6b.hex_6e.Thm_IsCadlag_not_accPt_largeLeftJumpSet_BM8fd8dc52
import Theorems.hex_f5.hex_81.Thm_IsRightContinuous_comp_of_monotone_of_continuous
import Theorems.hex_7a.hex_96.Thm_MeasureTheory_Martingale_indexComap
import Theorems.hex_9e.hex_83.Thm_MeasureTheory_Martingale_indicator
import Theorems.hex_49.hex_60.Thm_MeasureTheory_Martingale_stronglyMeasurable_u0027__p2m_772617131d2e
import Theorems.hex_ea.hex_da.Thm_MeasureTheory_Martingale_submartingale_convex_comp
import Theorems.hex_2b.hex_ce.Thm_MeasureTheory_Martingale_submartingale_norm
import Theorems.hex_e2.hex_df.Thm_MeasureTheory_Submartingale_indexComap
import Theorems.hex_5d.hex_20.Thm_MeasureTheory_Submartingale_monotone_convex_comp
import Theorems.hex_ed.hex_72.Thm_ProbabilityTheory_maximal_ineq_countable_ennreal
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Adapted

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

/-! # Doob's Lᵖ inequality

-/


open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]



-- TODO: Mathlib version uses `ε • (P ...) ≤ ENNReal.ofReal (∫ ω in ..., ... ∂P)`
-- which should be changed to `ε • (P.real ...) ≤ ∫ ω in ..., ... ∂P`,
-- using the more recent `Measure.real` API as follows:

-- NB: This might be shortended, if the mathlib result is generalized to
-- a more general discrete index space.

variable [Countable ι]

-- TODO: add this to Mathlib
attribute [aesop (rule_sets := [finiteness]) safe apply] ENNReal.nnreal_smul_ne_top

theorem solution {a : ℝ≥0} {b : ℝ} :
    ENNReal.ofReal (a • b) = a • ENNReal.ofReal b := by
  erw [ENNReal.ofReal_mul (by simp)]
  simp
  rfl
