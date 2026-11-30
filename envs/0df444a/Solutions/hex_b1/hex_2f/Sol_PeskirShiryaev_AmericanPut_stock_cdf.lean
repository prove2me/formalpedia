-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.stock_cdf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:18.185795+00:00
-- url     : https://prove2.me/submissions/55b3a506-33d5-42de-b33d-fa08275a9349

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

theorem stock_cdf_aux_std {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (u : ℝ) (hu : 0 < u)
    (a : ℝ) :
    (M.P {ω | M.B u.toNNReal ω / Real.sqrt u ≤ a}).toReal = normalCDF a := by
  have := M.probability
  have hB := M.brownian.toIsPreBrownianReal.hasLaw_eval u.toNNReal
  have hZ := gaussianReal_div_const hB (Real.sqrt u)
  have hZ' : HasLaw (fun ω => M.B u.toNNReal ω / Real.sqrt u) (gaussianReal 0 1) M.P := by
    convert hZ using 2
    · simp
    · ext
      simp [Real.sq_sqrt hu.le, Real.coe_toNNReal _ hu.le, hu.ne']
  clear hZ
  rw [hZ'.measure_eq (p := fun z => z ≤ a) measurableSet_Iic]
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg (s := {x : ℝ | x ≤ a}) measurableSet_Iic
      (fun _ _ => gaussianPDFReal_nonneg _ _ _))]
  unfold normalCDF gaussianPDFReal
  rw [integral_const_mul]
  simp
  left; rfl

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (u x y : ℝ)
    (hu : 0 < u) (hx : 0 ≤ x) :
    (M.P {ω | M.stock x u.toNNReal ω ≤ y}).toReal = M.transitionCDF u x y := by
  have := M.probability
  have hu' : ((u.toNNReal : ℝ)) = u := Real.coe_toNNReal _ hu.le
  unfold Model.transitionCDF
  simp only [show ¬ u ≤ 0 from not_le.mpr hu, if_false]
  rcases hx.lt_or_eq with hx | rfl
  · simp only [hx.ne', if_false, hx, if_true]
    by_cases hy : 0 < y
    · simp only [hy, if_true]
      rw [← stock_cdf_aux_std M u hu]
      congr 2
      ext ω
      simp only [Set.mem_ofPred_eq, Model.stock, hu']
      have hs := Real.sqrt_pos.mpr hu
      have hσ := M.sigma_pos
      rw [← le_div_iff₀' hx, ← Real.le_log_iff_exp_le (div_pos hy hx),
        le_div_iff₀ (mul_pos hσ hs), div_mul_eq_mul_div]
      have e : M.B u.toNNReal ω * (M.sigma * √u) / √u = M.sigma * M.B u.toNNReal ω := by
        field_simp
      rw [e]
      constructor
      · intro h; linarith
      · intro h; linarith
    · simp only [hy, if_false]
      have : {ω | M.stock x u.toNNReal ω ≤ y} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Model.stock]
        exact lt_of_le_of_lt (not_lt.mp hy) (mul_pos hx (Real.exp_pos _))
      simp [this]
  · simp only [if_true]
    by_cases hy : 0 ≤ y
    · have : {ω | M.stock 0 u.toNNReal ω ≤ y} = Set.univ := by
        ext ω; simp [Model.stock, hy]
      simp [this, hy]
    · have : {ω | M.stock 0 u.toNNReal ω ≤ y} = ∅ := by
        ext ω; simp [Model.stock]; linarith [not_le.mp hy]
      simp [this, hy]
