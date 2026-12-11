-- Prove2me | solution 1 for StableMatchingBounds.ae_injective_revealPriority
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:02:57.531416+00:00
-- url     : https://prove2.me/submissions/b44075d8-d753-4534-97b9-6caf82d70ed3

import Mathlib
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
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
import Theorems.hex_df.hex_34.Thm_StableMatchingBounds_iIndepFun_revealPriority

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

/-- 任意の男性の優先度は単位区間上の一様分布に従う。 -/
private theorem measurePreserving_revealPriority_eval {n : ℕ} (smp : SMP n) (m : smp.Man) :
    MeasurePreserving (fun U : RevealPriority smp => U m)
      (revealPriorityMeasure smp) ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  letI := unitInterval_isProbabilityMeasure
  exact measurePreserving_eval (fun _ : smp.Man => (volume : Measure ℝ).restrict (Set.Icc 0 1)) m

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

open StableMatchingBounds


theorem solution {n : ℕ} (smp : SMP n) :
    ∀ᵐ U ∂(revealPriorityMeasure smp), Function.Injective U := by
  let pointMeasure : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure pointMeasure := unitInterval_isProbabilityMeasure
  -- 固定した実数との一致は確率 0 であり、積分して対角線の測度も 0 になる。
  have hOffDiagonal : ∀ᵐ z : ℝ × ℝ ∂(pointMeasure.prod pointMeasure), z.1 ≠ z.2 := by
    have hMeasurable : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    apply (Measure.ae_prod_iff_ae_ae hMeasurable).mpr
    refine Filter.Eventually.of_forall fun x => ?_
    rw [ae_iff]
    simp

  change ∀ᵐ U : RevealPriority smp ∂(revealPriorityMeasure smp),
    ∀ i j : smp.Man, U i = U j → i = j
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ => hij
  · have hi : Measurable (fun U : RevealPriority smp => U i) := measurable_pi_apply i
    have hj : Measurable (fun U : RevealPriority smp => U j) := measurable_pi_apply j
    have hPair := (indepFun_iff_map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).mp
      ((iIndepFun_revealPriority smp).indepFun hij)
    rw [(measurePreserving_revealPriority_eval smp i).map_eq,
      (measurePreserving_revealPriority_eval smp j).map_eq] at hPair
    have hProjection : MeasurePreserving (fun U : RevealPriority smp => (U i, U j))
        (revealPriorityMeasure smp) (pointMeasure.prod pointMeasure) :=
      ⟨hi.prodMk hj, hPair⟩
    exact (hProjection.quasiMeasurePreserving.ae hOffDiagonal).mono fun _ hNe hEq =>
      (hNe hEq).elim
