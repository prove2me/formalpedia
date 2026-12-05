-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceLaplaceRightContinuousZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:45:18.683725+00:00
-- url     : https://prove2.me/submissions/3c022d8c-d17a-4c73-adcd-90f4c83f51a8

import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_bb.hex_b0.Thm_Kyprianou_Ch08_StageB_laplaceMGFRightLimitZero
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.LeftRightNhds

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The Chapter 8 source Laplace exponent tends to zero as the
    nonnegative Laplace argument decreases to zero. -/
theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F,A,_,_,_,_,hAψ⟩ := source_filtered_avram_exact_triplet P D ψ hψ
  let m : ℝ → ℝ := fun b => ∫ w, Real.exp (b*A.X 1 w) ∂P
  have hI : Integrable (fun w => Real.exp (A.X 1 w)) P := by
    simpa only [one_mul] using (A.laplace 1 1 zero_le_one).1
  have hm : Tendsto m (𝓝[>] 0) (𝓝 1) :=
    laplaceMGFRightLimitZero P (A.X 1) A.adapted.measurable hI
  have hlog : Tendsto (Real.log ∘ m) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.log_one] using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hm
  apply hlog.congr'
  filter_upwards [show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin] with b hb
  change Real.log (m b) = ψ b
  have h := (A.laplace 1 b hb.le).2
  change m b = Real.exp (((1 : ℝ≥0) : ℝ)*A.ψ b) at h
  rw [h,NNReal.coe_one,one_mul,Real.log_exp,hAψ b hb.le]
