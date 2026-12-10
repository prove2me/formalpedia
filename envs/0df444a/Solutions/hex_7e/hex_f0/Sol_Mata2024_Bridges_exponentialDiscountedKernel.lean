-- Prove2me | solution 1 for Mata2024.Bridges.exponentialDiscountedKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:36:48.69098+00:00
-- url     : https://prove2.me/submissions/8e6b130e-f059-4d4a-a3ad-ceca845ed245

import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (q r : ℝ) (hr : 0 < r) (g : ℝ≥0 → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-q*t))*g t.toNNReal ∂expMeasure r) =
      ENNReal.ofReal r*(∫⁻ t in Ici (0:ℝ),ENNReal.ofReal (Real.exp (-(q+r)*t))*g t.toNNReal) := by
  let k (t : ℝ) := ENNReal.ofReal (Real.exp (-(q+r)*t))*g t.toNNReal
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))*g t.toNNReal
  have hmE (a : ℝ) : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-a*t))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hmK : Measurable k := (hmE _).mul (hg.comp measurable_real_toNNReal)
  have hmF : Measurable f := (hmE _).mul (hg.comp measurable_real_toNNReal)
  have hm : Measurable (exponentialPDF r) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r)
  change (∫⁻ t, f t ∂volume.withDensity (exponentialPDF r)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hmF]
  have h (t : ℝ) : (exponentialPDF r * f) t =
      (Ici (0:ℝ)).indicator (fun s => ENNReal.ofReal r*k s) t := by
    change exponentialPDF r t*f t = _
    by_cases ht : 0 ≤ t
    · have hmem : t ∈ Ici (0:ℝ) := ht
      rw [Set.indicator_of_mem hmem,exponentialPDF_of_nonneg ht,ENNReal.ofReal_mul hr.le]
      dsimp [f,k]
      have he : -(q+r)*t = -(r*t)+t * -q := by ring
      rw [he,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
      ac_rfl
    · have hmem : t ∉ Ici (0:ℝ) := ht
      rw [Set.indicator_of_notMem hmem,exponentialPDF_of_neg (lt_of_not_ge ht),zero_mul]
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Ici,lintegral_const_mul _ hmK]
