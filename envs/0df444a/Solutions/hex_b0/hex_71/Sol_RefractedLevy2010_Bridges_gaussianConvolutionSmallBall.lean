-- Prove2me | solution 1 for RefractedLevy2010.Bridges.gaussianConvolutionSmallBall
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:06:56.353169+00:00
-- url     : https://prove2.me/submissions/96c17d04-9f20-48ba-a957-cdec409b3bdd

import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : 0 < v)
    (a : ℝ) (ha : 0 ≤ a) :
    ((μ.prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ => p.1+p.2)) {y | |y| ≤ a} ≤
      ENNReal.ofReal (2*a*(Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹) := by
  let C := (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hm : Measurable (fun p : ℝ × ℝ => p.1+p.2) := measurable_fst.add measurable_snd
  have hB : MeasurableSet {y : ℝ | |y| ≤ a} :=
    measurableSet_le measurable_id.abs measurable_const
  rw [Measure.map_apply hm hB,Measure.prod_apply (hB.preimage hm)]
  calc
    _ ≤ ∫⁻ _z, ENNReal.ofReal (2*a*C) ∂μ := by
      apply lintegral_mono
      intro z
      have hset : Prod.mk z ⁻¹' ((fun p : ℝ × ℝ => p.1+p.2) ⁻¹' {y : ℝ | |y| ≤ a}) =
          Icc (-a-z) (a-z) := by
        ext y
        simp only [mem_preimage,mem_setOf_eq,abs_le,mem_Icc]
        constructor <;> intro h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
      change gaussianReal 0 v (Prod.mk z ⁻¹' ((fun p : ℝ × ℝ => p.1+p.2) ⁻¹' {y : ℝ | |y| ≤ a})) ≤ ENNReal.ofReal (2*a*C)
      rw [hset, gaussianReal_apply_eq_integral 0 hv.ne']
      apply ENNReal.ofReal_le_ofReal
      have hM (y : ℝ) : gaussianPDFReal 0 v y ≤ C := by
        rw [gaussianPDFReal_def]
        exact mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      calc
        _ ≤ ∫ _y in Icc (-a-z) (a-z), C := setIntegral_mono_on
          (integrable_gaussianPDFReal _ _).restrict (integrableOn_const (by simp)) measurableSet_Icc
          (fun y _ => hM y)
        _ = _ := by
          rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
          simp only [smul_eq_mul]
          ring
    _ = _ := by simp [C]
