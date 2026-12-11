-- Prove2me | solution 1 for StableMatchingBounds.log_card_stableMatching_le_mul_geometricBenchmarkC0
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:17:10.799394+00:00
-- url     : https://prove2.me/submissions/9c20b01b-127a-41f6-b8e0-e30f6c696c67

import Mathlib
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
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
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_a7.hex_03.Def_StableMatchingBounds_Cone_PartnerChanges
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
import Definitions.hex_11.hex_4d.Def_StableMatchingBounds_Numerics_GeometricBenchmark
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_54.hex_fa.Def_StableMatchingBounds_Reveal_Distribution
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
import Theorems.hex_5c.hex_0f.Thm_StableMatchingBounds_expected_log_candidateCount_le_geometricBenchmarkC0
import Theorems.hex_c4.hex_2c.Thm_StableMatchingBounds_integrable_log_candidateCount
import Theorems.hex_fc.hex_9c.Thm_StableMatchingBounds_log_card_stableMatching_le_sum_expected_log_candidateCount

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

open StableMatchingBounds


theorem solution
    {n : ℕ} (smp : SMP n) :
    Real.log (Fintype.card smp.StableMatching : ℝ) ≤
      (n : ℝ) * geometricBenchmarkC0 := by
  let μ := revealPriorityMeasure smp
  have hAverage (m : smp.Man) :
      μ[fun U : RevealPriority smp =>
        𝔼 D, Real.log (candidateCount D U m : ℝ)] ≤ geometricBenchmarkC0 := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [integral_div, integral_finset_sum _ (fun D _ => integrable_log_candidateCount D m)]
    let count := Fintype.card (LowerSet (Rotation smp))
    have hCount : (count : ℝ) ≠ 0 := by
      have hPos : 0 < count := Fintype.card_pos
      exact_mod_cast hPos.ne'
    calc
      _ ≤ (∑ _D : LowerSet (Rotation smp), geometricBenchmarkC0) / (count : ℝ) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun D _ => expected_log_candidateCount_le_geometricBenchmarkC0 D m)
          (Nat.cast_nonneg _)
      _ = geometricBenchmarkC0 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_div_cancel_left₀ _ hCount
  calc
    _ ≤ ∑ m : smp.Man, μ[fun U : RevealPriority smp =>
        𝔼 D, Real.log (candidateCount D U m : ℝ)] :=
      log_card_stableMatching_le_sum_expected_log_candidateCount smp
    _ ≤ ∑ _m : smp.Man, geometricBenchmarkC0 := Finset.sum_le_sum (fun m _ => hAverage m)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, SMP.card_man, nsmul_eq_mul]
