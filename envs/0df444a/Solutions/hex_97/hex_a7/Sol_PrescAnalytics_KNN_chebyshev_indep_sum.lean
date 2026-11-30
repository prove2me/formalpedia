-- Prove2me | solution 1 for PrescAnalytics.KNN.chebyshev_indep_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:30:01.394261+00:00
-- url     : https://prove2.me/submissions/bf66fdc6-486b-43c3-b56a-3843163bef8b

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open PrescAnalytics.KNN

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [MeasurableSpace E]
    (S : ℕ → Ω → E) (hS_meas : ∀ i, Measurable (S i)) (hS_indep : iIndepFun S P)
    (f : ℕ → E → ℝ) (hf : ∀ i, Measurable (f i)) (B : ℝ) (hB : ∀ i e, |f i e| ≤ B)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    P {ω | ε ≤ |∑ i ∈ Finset.range n, (f i (S i ω) - ∫ ω', f i (S i ω') ∂P)|}
      ≤ ENNReal.ofReal ((∑ i ∈ Finset.range n, ∫ ω', (f i (S i ω')) ^ 2 ∂P) / ε ^ 2) := by
  set X : ℕ → Ω → ℝ := fun i ω => f i (S i ω) with hXdef
  have hXm : ∀ i, Measurable (X i) := fun i => (hf i).comp (hS_meas i)
  have hX2 : ∀ i, MemLp (X i) 2 P := fun i =>
    MemLp.of_bound (hXm i).aestronglyMeasurable B
      (Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using hB i (S i ω))
  have hind : iIndepFun X P := hS_indep.comp f hf
  set T : Ω → ℝ := ∑ i ∈ Finset.range n, X i with hT
  have hTapp : ∀ ω, T ω = ∑ i ∈ Finset.range n, X i ω := fun ω => by
    simp [hT, Finset.sum_apply]
  have hTint : ∫ ω, T ω ∂P = ∑ i ∈ Finset.range n, ∫ ω, X i ω ∂P := by
    simp_rw [hTapp]
    exact integral_finsetSum _ fun i _ => (hX2 i).integrable one_le_two
  have hTmem : MemLp T 2 P := memLp_finsetSum' _ fun i _ => hX2 i
  have hset : {ω | ε ≤ |∑ i ∈ Finset.range n, (f i (S i ω) - ∫ ω', f i (S i ω') ∂P)|}
      = {ω | ε ≤ |T ω - P[T]|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hTapp, hTint, Finset.sum_sub_distrib]
  rw [hset]
  refine (meas_ge_le_variance_div_sq hTmem hε).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
  rw [hT, IndepFun.variance_sum (fun i _ => hX2 i)
    (fun i _ j _ hij => hind.indepFun hij)]
  apply Finset.sum_le_sum
  intro i _
  refine (variance_le_expectation_sq (hXm i).aestronglyMeasurable).trans (le_of_eq ?_)
  rfl
