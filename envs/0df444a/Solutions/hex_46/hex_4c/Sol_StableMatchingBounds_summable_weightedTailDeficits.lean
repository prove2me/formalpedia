-- Prove2me | solution 1 for StableMatchingBounds.summable_weightedTailDeficits
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:21:31.114459+00:00
-- url     : https://prove2.me/submissions/584af2ea-7b69-4917-ad8a-4c5a848ed38a

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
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
import Theorems.hex_1b.hex_d6.Thm_StableMatchingBounds_measure_maxUnrevealedDepth_ge_withFixed

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 裾確率の不足分は非負であり、幾何分布の裾確率以下である。 -/
private theorem tailProbabilityDeficit_bounds {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    0 ≤ tailProbabilityDeficit D dir m x k ∧
      tailProbabilityDeficit D dir m x k ≤ (1 - x) ^ k := by
  unfold tailProbabilityDeficit
  refine ⟨sub_nonneg.mpr ?_, sub_le_self _ ENNReal.toReal_nonneg⟩
  have hBase : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have hTail := (measure_maxUnrevealedDepth_ge_withFixed D dir m x hx k hk).2
  rw [← ENNReal.ofReal_pow hBase] at hTail
  simpa only [ENNReal.toReal_ofReal (pow_nonneg hBase k)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail

/-- 正の深さにおける対数の増分は、零以上 `log 2` 以下である。 -/
private theorem logRatio_bounds {k : ℕ} (hk : 0 < k) (g : ℕ) :
    0 ≤ Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) ∧
      Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) ≤ Real.log 2 := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
  have hDenom : 0 < (g : ℝ) + k := by linarith
  have hLower : 1 ≤ ((g : ℝ) + k + 1) / ((g : ℝ) + k) :=
    (le_div_iff₀ hDenom).mpr (by linarith)
  have hUpper : ((g : ℝ) + k + 1) / ((g : ℝ) + k) ≤ 2 :=
    (div_le_iff₀ hDenom).mpr (by linarith)
  exact ⟨Real.log_nonneg hLower, Real.log_le_log (zero_lt_one.trans_le hLower) hUpper⟩

/-- 対数の増分は、どの確率測度に関しても可積分である。 -/
private theorem integrable_logRatio (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) :
    Integrable (fun g : ℕ => Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))) μ := by
  have hMeas : Measurable (fun g : ℕ =>
      Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))) := Measurable.of_discrete
  apply (integrable_const (Real.log 2)).mono' hMeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun g => by
    rw [Real.norm_of_nonneg (logRatio_bounds hk g).1]
    exact (logRatio_bounds hk g).2

/-- 正の深さの重みは非負であり、`log 2` 以下である。 -/
private theorem tailDeficitWeight_bounds
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    0 ≤ tailDeficitWeight x k ∧ tailDeficitWeight x k ≤ Real.log 2 := by
  rw [tailDeficitWeight, dif_pos hx]
  let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  letI : IsProbabilityMeasure μ := inferInstance
  refine ⟨integral_nonneg (fun g => (logRatio_bounds hk g).1), ?_⟩
  have h := integral_mono (integrable_logRatio μ hk)
    (integrable_const (Real.log 2)) (fun g => (logRatio_bounds hk g).2)
  simpa [Measure.real_def] using h

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n} (D : LowerSet (Rotation smp)) (m : smp.Man)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ =>
      (tailProbabilityDeficit D .backward m x (k + 1) +
        tailProbabilityDeficit D .forward m x (k + 1)) * tailDeficitWeight x (k + 1)) := by
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have hy' : 1 - x < 1 := by linarith [hx.1]
  have hGeom := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hy hy')
  apply (hGeom.mul_left (2 * Real.log 2)).of_nonneg_of_le
  · intro k
    have hk := Nat.zero_lt_succ k
    exact mul_nonneg
      (add_nonneg (tailProbabilityDeficit_bounds D .backward m hx hk).1
        (tailProbabilityDeficit_bounds D .forward m hx hk).1)
      (tailDeficitWeight_bounds hx hk).1
  · intro k
    have hk := Nat.zero_lt_succ k
    calc
      _ ≤ ((1 - x) ^ (k + 1) + (1 - x) ^ (k + 1)) * Real.log 2 :=
        mul_le_mul
          (add_le_add (tailProbabilityDeficit_bounds D .backward m hx hk).2
            (tailProbabilityDeficit_bounds D .forward m hx hk).2)
          (tailDeficitWeight_bounds hx hk).2 (tailDeficitWeight_bounds hx hk).1
          (add_nonneg (pow_nonneg hy _) (pow_nonneg hy _))
      _ = _ := by ring
