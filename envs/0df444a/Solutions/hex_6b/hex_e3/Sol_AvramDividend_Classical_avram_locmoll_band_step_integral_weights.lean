-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_step_integral_weights
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:16:00.646124+00:00
-- url     : https://prove2.me/submissions/9caf499f-1185-4dac-ab5b-35c4653258a4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (v : ℕ → ℝ) (N : ℕ) (f : ℕ → ℝ) :
    (∫ t, ∑ i ∈ Finset.range N,
      (Ioc (v i) (v (i+1))).indicator (fun _ : ℝ => f i) t ∂μ) =
        ∑ i ∈ Finset.range N, (μ (Ioc (v i) (v (i+1)))).toReal * f i := by 
  classical
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator measurableSet_Ioc, integral_const]
    simp only [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
  · intro i hi
    exact (integrable_const _).indicator measurableSet_Ioc
