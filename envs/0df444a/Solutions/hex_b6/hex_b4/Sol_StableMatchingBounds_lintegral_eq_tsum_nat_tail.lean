-- Prove2me | solution 1 for StableMatchingBounds.lintegral_eq_tsum_nat_tail
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:05:30.839993+00:00
-- url     : https://prove2.me/submissions/c0be62c8-edc3-4b41-94fe-705564bc90f5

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

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds


theorem solution
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (f : ℕ → ℝ) (hf : Monotone f) (h0 : 0 ≤ f 0) :
    (∫⁻ n, ENNReal.ofReal (f n) ∂μ) =
      ENNReal.ofReal (f 0) +
        ∑' k : ℕ, ENNReal.ofReal (f (k + 1) - f k) * μ (Set.Ici (k + 1)) := by
  classical
  let jump (k : ℕ) := ENNReal.ofReal (f (k + 1) - f k)
  let term (k : ℕ) : ℕ → ℝ≥0∞ := (Set.Ici (k + 1)).indicator (fun _ => jump k)
  have hTelescoping (n : ℕ) :
      ENNReal.ofReal (f n) = ENNReal.ofReal (f 0) + ∑ k ∈ Finset.range n, jump k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      dsimp only [jump]
      rw [← ENNReal.ofReal_add (h0.trans (hf (Nat.zero_le n)))
        (sub_nonneg.mpr (hf (Nat.le_succ n)))]
      congr 1
      ring
  have hPointwise (n : ℕ) :
      ENNReal.ofReal (f n) = ENNReal.ofReal (f 0) + ∑' k, term k n := by
    have hSum : (∑' k, term k n) = ∑ k ∈ Finset.range n, jump k := by
      rw [tsum_eq_sum (s := Finset.range n)]
      · apply Finset.sum_congr rfl
        intro k hk
        exact Set.indicator_of_mem (Nat.succ_le_of_lt (Finset.mem_range.mp hk)) _
      · intro k hk
        exact Set.indicator_of_notMem (fun h => hk (Finset.mem_range.mpr h)) _
    rw [hSum]
    exact hTelescoping n
  rw [lintegral_congr_ae (Filter.Eventually.of_forall hPointwise),
    lintegral_add_left (f := fun _ : ℕ => ENNReal.ofReal (f 0)) measurable_const,
    lintegral_const, measure_univ, mul_one]
  have hMeas (k : ℕ) : Measurable (term k) := Measurable.of_discrete
  rw [lintegral_tsum (fun k => (hMeas k).aemeasurable)]
  congr 1
  apply tsum_congr
  intro k
  change (∫⁻ n, (Set.Ici (k + 1)).indicator (fun _ : ℕ => jump k) n ∂μ) = _
  rw [lintegral_indicator measurableSet_Ici, lintegral_const, Measure.restrict_apply_univ]
