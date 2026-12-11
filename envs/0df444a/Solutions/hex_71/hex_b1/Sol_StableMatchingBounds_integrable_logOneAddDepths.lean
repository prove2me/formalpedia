-- Prove2me | solution 1 for StableMatchingBounds.integrable_logOneAddDepths
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:11:18.838873+00:00
-- url     : https://prove2.me/submissions/7a9c05f7-3689-42ea-bb5d-a70375381ab0

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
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
import Theorems.hex_fd.hex_4d.Thm_StableMatchingBounds_measurable_maxUnrevealedDepth

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

namespace StableMatchingBounds

/-- 最大未公開深度は指定方向の鎖の長さ以下である。 -/
private theorem maxUnrevealedDepth_le_length
    {n : ℕ} {smp : SMP n} (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (U : RevealPriority smp) (m : smp.Man) :
    Cone.maxUnrevealedDepth D dir U m ≤ (OutwardRotation.manChainList D dir m).length := by
  classical
  unfold Cone.maxUnrevealedDepth
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (D : LowerSet (Rotation smp)) (m : smp.Man)
    {U V : α → RevealPriority smp} (hU : Measurable U) (hV : Measurable V) :
    Integrable (fun a => Cone.logOneAddDepths D (U a) (V a) m) μ := by
  have hCast : Measurable (fun k : ℕ => (k : ℝ)) := Measurable.of_discrete
  have hL := hCast.comp ((measurable_maxUnrevealedDepth D .backward m).comp hU)
  have hR := hCast.comp ((measurable_maxUnrevealedDepth D .forward m).comp hV)
  have hMeas : Measurable (fun a => Cone.logOneAddDepths D (U a) (V a) m) :=
    Real.measurable_log.comp ((measurable_const.add hL).add hR)
  let B : ℝ :=
    ((OutwardRotation.manChainList D .backward m).length : ℝ) +
      ((OutwardRotation.manChainList D .forward m).length : ℝ)
  apply (integrable_const B).mono' hMeas.aestronglyMeasurable
  filter_upwards with a
  let l := Cone.maxUnrevealedDepth D .backward (U a) m
  let r := Cone.maxUnrevealedDepth D .forward (V a) m
  change ‖Real.log (1 + (l : ℝ) + (r : ℝ))‖ ≤ B
  have hl : (l : ℝ) ≤ ((OutwardRotation.manChainList D .backward m).length : ℝ) := by
    exact_mod_cast maxUnrevealedDepth_le_length D .backward (U a) m
  have hr : (r : ℝ) ≤ ((OutwardRotation.manChainList D .forward m).length : ℝ) := by
    exact_mod_cast maxUnrevealedDepth_le_length D .forward (V a) m
  have hl0 : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  have hLog := Real.log_le_sub_one_of_pos (show 0 < 1 + (l : ℝ) + (r : ℝ) by linarith)
  dsimp [B]
  linarith
