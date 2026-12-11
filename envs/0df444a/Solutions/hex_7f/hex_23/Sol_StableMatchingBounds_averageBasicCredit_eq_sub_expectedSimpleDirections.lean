-- Prove2me | solution 1 for StableMatchingBounds.averageBasicCredit_eq_sub_expectedSimpleDirections
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:20:34.993862+00:00
-- url     : https://prove2.me/submissions/a2c168ed-5cbf-4ae9-bd3d-e3562d76bd82

import Mathlib
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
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
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_64.hex_0a.Def_StableMatchingBounds_AdditiveSavings_SupportSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_37.hex_19.Def_StableMatchingBounds_BasicSavings_BasicCredit
import Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_17.hex_52.Def_StableMatchingBounds_BasicSavings_PointedMatching
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_d9.hex_d9.Def_StableMatchingBounds_BasicSavings_SimpleFrequency
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_a7.hex_03.Def_StableMatchingBounds_Cone_PartnerChanges
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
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
import Theorems.hex_17.hex_cf.Thm_StableMatchingBounds_sum_basicCredit

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- クラス B と C は互いに素である。 -/
private theorem disjoint_classB_classC
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    Disjoint (classB D dir) (classC D dir) := by
  apply Set.disjoint_left.mpr
  intro m hB hC
  have h : 4 ≤ Cone.kthSupportSize D dir m 2 := hB.2
  rw [hC.2] at h
  norm_num at h

end StableMatchingBounds

open StableMatching StableMatching.SMP

open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- Simple の指示値を足すと、クラス B と C の人数の和になる。 -/
private theorem sum_simpleIndicator
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    letI := Classical.propDecidable
    (∑ m : smp.Man, if IsSimple D dir m then (1 : ℝ) else 0) =
      ((classB D dir).ncard + (classC D dir).ncard : ℝ) := by
  classical
  let S := classB D dir ∪ classC D dir
  have hFilter :
      (Finset.univ.filter fun m : smp.Man => IsSimple D dir m) = (Set.toFinite S).toFinset := by
    ext m
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset, S,
      Set.mem_union] using isSimple_iff_mem_classB_or_classC D dir m
  rw [← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card S (Set.toFinite S)]
  exact_mod_cast Set.ncard_union_eq (disjoint_classB_classC D dir)

/-- 一方向のクレジットを平均すると、simple な男性の割合で表せる。 -/
private theorem expect_basicCredit_eq_sub
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (hn : 0 < n) :
    letI := Classical.propDecidable
    (𝔼 m : smp.Man, basicCredit D dir m) =
      savingDelta 1 - (savingDelta 1 - savingDelta 2) *
        (𝔼 m : smp.Man, (if IsSimple D dir m then (1 : ℝ) else 0)) := by
  classical
  simp only [Fintype.expect_eq_sum_div_card, SMP.card_man, sum_basicCredit, sum_simpleIndicator]
  have hnReal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

end StableMatchingBounds

open StableMatching StableMatching.SMP

open scoped BigOperators

open StableMatchingBounds

variable {n : ℕ} {smp : SMP n}


theorem solution
    (smp : SMP n) (hn : 0 < n) :
    averageBasicCredit smp =
      2 * savingDelta 1 -
        (savingDelta 1 - savingDelta 2) * expectedSimpleDirections smp := by
  classical
  let simple (dir : OutwardDirection) (D : LowerSet (Rotation smp)) (m : smp.Man) : ℝ :=
    if IsSimple D dir m then 1 else 0
  have hSimple : expectedSimpleDirections smp =
      𝔼 D : LowerSet (Rotation smp), 𝔼 m : smp.Man,
        (simple .forward D m + simple .backward D m) := by
    unfold expectedSimpleDirections
    rw [← Finset.univ_product_univ, Finset.expect_product]
  have hCredit (D : LowerSet (Rotation smp)) :
      (𝔼 m : smp.Man, (basicCredit D .forward m + basicCredit D .backward m)) =
        2 * savingDelta 1 - (savingDelta 1 - savingDelta 2) *
          (𝔼 m : smp.Man, (simple .forward D m + simple .backward D m)) := by
    simp only [simple, Finset.expect_add_distrib, expect_basicCredit_eq_sub D _ hn]
    ring
  calc
    averageBasicCredit smp = 𝔼 D : LowerSet (Rotation smp),
        (2 * savingDelta 1 - (savingDelta 1 - savingDelta 2) *
          (𝔼 m : smp.Man, (simple .forward D m + simple .backward D m))) :=
      Finset.expect_congr rfl (fun D _ => hCredit D)
    _ = _ := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect, ← hSimple]
