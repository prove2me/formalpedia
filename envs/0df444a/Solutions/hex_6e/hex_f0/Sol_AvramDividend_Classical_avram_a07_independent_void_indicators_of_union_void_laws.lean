-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_independent_void_indicators_of_union_void_laws
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:29:11.256346+00:00
-- url     : https://prove2.me/submissions/bd763523-d2ff-4852-a171-e8dabd6460d0

import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.ENNReal.BigOperators
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem solution
    {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) (M : Ω → Measure E) (B : ι → Set E)
    (hMeas : ∀ i, MeasurableSet (B i))
    (hEval : ∀ i, Measurable (fun ω => M ω (B i)))
    (hDisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hFin : ∀ i, ν (B i) ≠ ⊤)
    (hVoid : ∀ S : Finset ι,
      P {ω | M ω (⋃ i ∈ S, B i) = 0} =
        ENNReal.ofReal (Real.exp (-(ν (⋃ i ∈ S, B i)).toReal))) :
    iIndepFun (fun i ω => if M ω (B i) = 0 then (0 : ℕ) else 1) P := by
  classical
  let A : ι → Set Ω := fun i => {ω | M ω (B i) = 0}
  have hA (i : ι) : MeasurableSet (A i) := (hEval i) (measurableSet_singleton 0)
  have hSingle (i : ι) : P (A i) = ENNReal.ofReal (Real.exp (-(ν (B i)).toReal)) := by
    simpa [A] using hVoid {i}
  have hInd : iIndepSet A P := by
    rw [iIndepSet_iff_meas_biInter hA]
    intro S
    have hUnion : (⋂ i ∈ S, A i) = {ω | M ω (⋃ i ∈ S, B i) = 0} := by
      ext ω
      simp only [mem_iInter,A,mem_setOf_eq]
      constructor
      · intro h
        apply le_antisymm _ bot_le
        calc
          M ω (⋃ i ∈ S, B i) ≤ ∑ i ∈ S, M ω (B i) := measure_biUnion_finset_le S B
          _ = 0 := Finset.sum_eq_zero h
      · intro h i hi
        have hsub : B i ⊆ ⋃ k ∈ S, B k := subset_iUnion_of_subset i
          (subset_iUnion_of_subset hi Subset.rfl)
        exact le_antisymm ((measure_mono hsub).trans_eq h) bot_le
    have hDisjS : (↑S : Set ι).PairwiseDisjoint B := fun i _ j _ hij => hDisj hij
    rw [hUnion,hVoid S,measure_biUnion_finset hDisjS (fun i _ => hMeas i),
      ENNReal.toReal_sum (fun i _ => hFin i),← Finset.sum_neg_distrib,Real.exp_sum]
    simp_rw [hSingle]
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg _)
  have hI : iIndepFun (fun i => (A i).indicator fun _ω => (1 : ℕ)) P :=
    hInd.iIndepFun_indicator
  have hComp := hI.comp (fun _ (k : ℕ) => 1-k) (fun _ => measurable_const.sub measurable_id)
  have heq : (fun i ω => if M ω (B i) = 0 then (0 : ℕ) else 1) =
      (fun i => (fun k : ℕ => 1-k) ∘ ((A i).indicator fun _ω => (1 : ℕ))) := by
    funext i ω
    by_cases h : M ω (B i) = 0
    · simp [A,h]
    · simp [A,h]
  rw [heq]
  exact hComp
