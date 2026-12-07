-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.positive_exponential_tail_determines_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:17:31.164117+00:00
-- url     : https://prove2.me/submissions/b8159f37-f320-4a09-89c8-a08138011f08

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

theorem solution (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (l : ℝ) (hl : 0 < l)
    (h : ∀ b : ℝ, 0 < b → Q (Ioi b) = ENNReal.ofReal (Real.exp (-(l*b)))) :
    Q = expMeasure l := by
  letI : IsProbabilityMeasure (expMeasure l) := isProbabilityMeasure_expMeasure hl
  have h0 : Q (Ioi 0) = 1 := by
    refine le_antisymm (by simpa using measure_mono (μ := Q) (subset_univ (Ioi (0 : ℝ)))) ?_
    have hT : Tendsto (fun b : ℝ => ENNReal.ofReal (Real.exp (-(l*b))))
          (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have HC : Continuous (fun b : ℝ => ENNReal.ofReal (Real.exp (-(l*b)))) :=
        ENNReal.continuous_ofReal.comp ((continuous_const.mul continuous_id).neg.rexp)
      have HH := (HC.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using HH
    haveI : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
    apply le_of_tendsto hT
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [← h b hb]
    exact measure_mono (Ioi_subset_Ioi hb.le)
  have hExp0 : expMeasure l (Ioi 0) = 1 := by
    simpa using AvramDividend.Classical.avram_ws01e_b_expMeasure_strict_survival_real l 0 hl le_rfl
  have hAll (b : ℝ) : Q (Ioi b) = expMeasure l (Ioi b) := by
    by_cases hb : 0 < b
    · exact (h b hb).trans (AvramDividend.Classical.avram_ws01e_b_expMeasure_strict_survival_real l b hl hb.le).symm
    · have hSub : Ioi (0 : ℝ) ⊆ Ioi b := Ioi_subset_Ioi (le_of_not_gt hb)
      have hQ : Q (Ioi b) = 1 := le_antisymm
        (by simpa using measure_mono (μ := Q) (subset_univ (Ioi b)))
        (by rw [← h0]; exact measure_mono hSub)
      have hE : expMeasure l (Ioi b) = 1 := le_antisymm
        (by simpa using measure_mono (μ := expMeasure l) (subset_univ (Ioi b)))
        (by rw [← hExp0]; exact measure_mono hSub)
      exact hQ.trans hE.symm
  apply Measure.ext_of_Iic
  intro b
  rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _),measure_univ,measure_univ,hAll]
