-- Prove2me | solution 1 for StableMatchingBounds.basicCredit_le_supportSizeSaving_one_add_two
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:54:07.727692+00:00
-- url     : https://prove2.me/submissions/598a246b-d929-4667-9086-c2c03ff56764

import Mathlib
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
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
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

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- 正の深さでの基準節約量は非負である。 -/
private theorem savingDelta_nonneg_of_pos {d : ℕ} (hd : 0 < d) : 0 ≤ savingDelta d := by
  unfold savingDelta
  apply tsum_nonneg
  intro i
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hj : 0 < (d : ℝ) + i := by positivity
  have hLog : 0 ≤ Real.log (((d : ℝ) + i + 1) / ((d : ℝ) + i)) :=
    Real.log_nonneg ((le_div_iff₀ hj).mpr (by linarith))
  exact div_nonneg (mul_nonneg (by norm_num) hLog) (by positivity)

/-- 計上条件から support サイズの下界が従えば、その深さのクレジットを引ける。 -/
private theorem ite_savingDelta_le_supportSizeSaving
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (d : ℕ) (hd : 0 < d) (p : Prop) [Decidable p]
    (hSize : p → ((d + 2 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d) :
    (if p then savingDelta d else 0) ≤ supportSizeSaving D dir m d := by
  have hDelta := savingDelta_nonneg_of_pos hd
  have hScale : savingDelta d ≤ (1 + (d + 1 : ℝ) / (d + 4 : ℝ)) * savingDelta d :=
    le_mul_of_one_le_left hDelta (le_add_of_nonneg_right (by positivity))
  by_cases hThree : ((d + 3 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d
  · rw [supportSizeSaving, if_pos hThree]
    split_ifs
    · exact hScale
    · exact hDelta.trans hScale
  · rw [supportSizeSaving, if_neg hThree]
    by_cases hp : p
    · rw [if_pos hp, if_pos (hSize hp)]
    · rw [if_neg hp]
      split_ifs
      · exact hDelta
      · exact le_rfl

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

open StableMatchingBounds

variable {n : ℕ} {smp : SMP n}


theorem solution
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    basicCredit D dir m ≤
      supportSizeSaving D dir m 1 + supportSizeSaving D dir m 2 := by
  classical
  have hOne : (if IsSimple D dir m then 0 else savingDelta 1) ≤
      supportSizeSaving D dir m 1 := by
    rw [← ite_not]
    apply ite_savingDelta_le_supportSizeSaving D dir m 1 (by decide)
    intro hm
    have hLower : 2 ≤ Cone.kthSupportSize D dir m 1 := Cone.succ_le_kthSupportSize D dir m 1
    have hLt : 2 < Cone.kthSupportSize D dir m 1 :=
      lt_of_le_of_ne hLower (fun h => hm h.symm)
    exact (ENat.add_one_le_iff (by simp)).mpr hLt
  have hTwo : (if m ∈ classB D dir ∪ classI D dir then savingDelta 2 else 0) ≤
      supportSizeSaving D dir m 2 := by
    apply ite_savingDelta_le_supportSizeSaving D dir m 2 (by decide)
    rintro (hB | ⟨a, rfl⟩)
    · exact hB.2
    · exact (kthSupportSize_imageOfC D dir a).2
  exact add_le_add hOne hTwo
