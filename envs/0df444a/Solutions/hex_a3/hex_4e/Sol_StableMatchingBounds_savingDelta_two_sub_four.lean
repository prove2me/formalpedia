-- Prove2me | solution 1 for StableMatchingBounds.savingDelta_two_sub_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:13:17.29995+00:00
-- url     : https://prove2.me/submissions/f4f15822-07d3-4d7f-a4b2-49ddf0bb0cd2

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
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
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_1e.hex_d2.Def_StableMatchingBounds_Numerics_BasicSavings
import Definitions.hex_11.hex_4d.Def_StableMatchingBounds_Numerics_GeometricBenchmark
import Definitions.hex_98.hex_b1.Def_StableMatchingBounds_Numerics_LocalCharging
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation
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

open scoped BigOperators

open StableMatchingBounds



theorem aux (d : ℕ) (hd : 0 < d) :
    savingDelta d - savingDelta (d + 1) =
      2 * Real.log (((d : ℝ) + 1) / (d : ℝ)) /
        (((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3)) := by
  have hsum : ∀ e : ℕ, 0 < e → Summable (fun i : ℕ =>
      2 * Real.log ((((e:ℝ) + i) + 1) / ((e:ℝ) + i)) / ((((e:ℝ) + i) + 1) * (((e:ℝ) + i) + 2) * (((e:ℝ) + i) + 3))) := by
    intro e he
    have hs : Summable (fun i : ℕ => 2 / ((e:ℝ) + i)^2) := by
      have := (summable_nat_add_iff e).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
      refine (this.mul_left 2).congr ?_
      intro i; simp [add_comm]; ring
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs
    · have hj : (0:ℝ) < (e:ℝ) + i := by positivity
      have : 0 ≤ Real.log ((((e:ℝ) + i) + 1) / ((e:ℝ) + i)) :=
        Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith)
      positivity
    · have hj : (1:ℝ) ≤ (e:ℝ) + i := by
        have : (1:ℝ) ≤ e := by exact_mod_cast he
        have : (0:ℝ) ≤ i := by positivity
        linarith
      set j := (e:ℝ) + i with hjdef
      have hj0 : 0 < j := by linarith
      have hl : Real.log ((j + 1) / j) ≤ 1 / j := by
        have := Real.log_le_sub_one_of_pos (show 0 < (j+1)/j by positivity)
        have h2 : (j+1)/j - 1 = 1/j := by field_simp; ring
        linarith
      have hD : 1 ≤ (j + 1) * (j + 2) * (j + 3) / j := by
        rw [le_div_iff₀ hj0]; nlinarith [mul_pos hj0 hj0]
      calc 2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3))
          ≤ 2 * (1 / j) / ((j + 1) * (j + 2) * (j + 3)) := by gcongr
        _ = 2 / (j * ((j + 1) * (j + 2) * (j + 3))) := by field_simp
        _ ≤ 2 / j^2 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith [mul_pos hj0 hj0, mul_pos hj0 hj0, hj0]
  unfold savingDelta
  rw [Summable.tsum_eq_zero_add (hsum d hd)]
  have h2 : (∑' b : ℕ, 2 * Real.log (((d:ℝ) + ((b+1:ℕ):ℝ) + 1) / ((d:ℝ) + ((b+1:ℕ):ℝ))) /
            (((d:ℝ) + ((b+1:ℕ):ℝ) + 1) * ((d:ℝ) + ((b+1:ℕ):ℝ) + 2) * ((d:ℝ) + ((b+1:ℕ):ℝ) + 3))) =
      ∑' i : ℕ, (2 * Real.log ((((d+1:ℕ):ℝ) + (i:ℝ) + 1) / (((d+1:ℕ):ℝ) + (i:ℝ))) /
            ((((d+1:ℕ):ℝ) + (i:ℝ) + 1) * (((d+1:ℕ):ℝ) + (i:ℝ) + 2) * (((d+1:ℕ):ℝ) + (i:ℝ) + 3))) := by
    apply tsum_congr; intro b; push_cast; ring_nf
  simp only [Nat.cast_zero, add_zero]
  rw [h2]
  ring

theorem solution :
    savingDelta 2 - savingDelta 4 = Real.log (3 : ℝ) / 60 := by
  have h2 := aux 2 (by norm_num)
  have h3 := aux 3 (by norm_num)
  have e : savingDelta 2 - savingDelta 4 = (savingDelta 2 - savingDelta 3) + (savingDelta 3 - savingDelta 4) := by ring
  have h3' : savingDelta 3 - savingDelta (2+1+1) = _ := h3
  rw [e]
  norm_num at h2 h3
  rw [h2, h3]
  have a : Real.log (3/2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have b : Real.log (4/3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [a, b]; ring
