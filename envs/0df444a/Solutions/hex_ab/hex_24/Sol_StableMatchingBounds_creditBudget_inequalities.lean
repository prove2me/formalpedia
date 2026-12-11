-- Prove2me | solution 1 for StableMatchingBounds.creditBudget_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:34:12.630843+00:00
-- url     : https://prove2.me/submissions/7f3e2bdd-a91f-47ca-b436-47ffdc45f2b5

import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_18.hex_57.Def_StableMatchingBounds_LocalCharging_Credit
import Definitions.hex_a3.hex_29.Def_StableMatchingBounds_Numerics_CreditBudgets
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_ba.hex_32.Thm_StableMatchingBounds_savingDelta_four_lt_one_div_192
import Theorems.hex_4b.hex_8a.Thm_StableMatchingBounds_savingDelta_sub_succ

open Filter Topology

open scoped BigOperators

namespace StableMatchingBounds

/-- 対数の下界から、節約量の差を有理式で下から抑える。 -/
private theorem savingAlpha_lower (d : ℕ) (hd : 0 < d) :
    4 / ((2 * (d : ℝ) + 1) * (d + 1 : ℝ) * (d + 2 : ℝ) * (d + 3 : ℝ)) ≤
      savingAlpha d := by
  let j : ℝ := d
  have hj : 0 < j := Nat.cast_pos.mpr hd
  rw [savingAlpha, savingDelta_sub_succ d hd]
  change 4 / ((2 * j + 1) * (j + 1) * (j + 2) * (j + 3)) ≤
    2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3))
  have hRatio : (j + 1) / j = 1 + 1 / j := by
    rw [add_div, div_self hj.ne']
  have hLog := Real.le_log_one_add_of_nonneg (show 0 ≤ 1 / j by positivity)
  have hFraction : 2 * (1 / j) / (1 / j + 2) = 2 / (2 * j + 1) := by
    field_simp
    ring
  rw [hFraction, ← hRatio] at hLog
  calc
    _ = 2 * (2 / (2 * j + 1)) / ((j + 1) * (j + 2) * (j + 3)) := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLog (by norm_num)) (by positivity)

/-- 深さ1・2・3での節約量の差を、それぞれ原稿の有理数で下から抑える。 -/
private theorem savingAlpha_lower_bounds :
    (1 / 18 : ℝ) ≤ savingAlpha 1 ∧
      (1 / 75 : ℝ) ≤ savingAlpha 2 ∧
      (1 / 210 : ℝ) ≤ savingAlpha 3 := by
  refine ⟨?_, ?_, ?_⟩
  · convert savingAlpha_lower 1 (by decide) using 1
    norm_num
  · convert savingAlpha_lower 2 (by decide) using 1
    norm_num
  · convert savingAlpha_lower 3 (by decide) using 1
    norm_num

end StableMatchingBounds

open Filter Topology

open scoped BigOperators

open StableMatchingBounds


theorem solution :
    4 * creditUnit < (1 / 2 : ℝ) * savingDelta 2 + savingDelta 3 ∧
      4 * creditUnit < (11 / 7 : ℝ) * savingDelta 3 + savingDelta 4 ∧
      10 * creditUnit < (2 / 5 : ℝ) * savingDelta 1 + savingDelta 2 ∧
      0 < savingDelta 1 - savingDelta 2 - 9 * creditUnit := by
  obtain ⟨h₁, h₂, h₃⟩ := savingAlpha_lower_bounds
  unfold savingAlpha at h₁ h₂ h₃
  norm_num at h₁ h₂ h₃
  unfold creditUnit
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, h₃, savingDelta_four_lt_one_div_192]
