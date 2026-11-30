-- Prove2me | solution 1 for integral_constant_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:42:46.507282+00:00
-- url     : https://prove2.me/submissions/77dca33c-824e-4f85-8d26-16a31cbaca84

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_b0.hex_78.Thm_log_one_plus_two_div_le
import Theorems.hex_e4.hex_2f.Thm_sqrt_add_le
import Theorems.hex_7c.hex_15.Thm_integral_sqrt_neg_log_Ioo
import Theorems.hex_2c.hex_0f.Thm_integrableOn_sqrt_neg_log

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution :
    ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) ≤
    Real.sqrt (Real.log 3) + Real.sqrt Real.pi / 2 := by
  -- Convert interval integral to set integral over Ioc 0 1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  -- Ioc 0 1 has the same integral as Ioo 0 1 for Lebesgue measure
  have h_Ioc_eq_Ioo : ∫ u in Set.Ioc (0 : ℝ) 1, Real.sqrt (Real.log (1 + 2 / u)) =
      ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log (1 + 2 / u)) :=
    MeasureTheory.integral_Ioc_eq_integral_Ioo
  rw [h_Ioc_eq_Ioo]
  -- Now we use the pointwise bound:
  -- For u ∈ (0, 1]: √(log(1+2/u)) ≤ √(log 3) + √(log(1/u))
  -- Note: log(1/u) = -log u for u > 0
  have h_pointwise : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Real.sqrt (Real.log (1 + 2 / u)) ≤
      Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u) := by
    intro u ⟨hu_pos, hu_lt⟩
    have hlog_one_u : Real.log (1 / u) = -Real.log u := by
      rw [one_div, Real.log_inv]
    have h_bound := log_one_plus_two_div_le hu_pos (le_of_lt hu_lt)
    rw [hlog_one_u] at h_bound
    -- We have: log(1+2/u) ≤ log 3 + (-log u)
    -- Need: √(log(1+2/u)) ≤ √(log 3) + √(-log u)
    have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    have hneg_log_nonneg : 0 ≤ -Real.log u := by
      rw [neg_nonneg]
      exact Real.log_nonpos (le_of_lt hu_pos) (le_of_lt hu_lt)
    calc Real.sqrt (Real.log (1 + 2 / u))
        ≤ Real.sqrt (Real.log 3 + (-Real.log u)) := by
          apply Real.sqrt_le_sqrt
          exact h_bound
        _ ≤ Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u) :=
          sqrt_add_le hlog3_nonneg hneg_log_nonneg
  -- Apply integral monotonicity using setIntegral_mono_on
  -- First establish integrability of RHS using our helper lemma
  -- IntegrableOn f s μ is defined as Integrable f (μ.restrict s)
  have h_Ioo_finite : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have h_const_int : MeasureTheory.IntegrableOn
      (fun _ : ℝ => Real.sqrt (Real.log 3)) (Set.Ioo (0 : ℝ) 1) volume :=
    MeasureTheory.integrableOn_const h_Ioo_finite
  have h_rhs_int : MeasureTheory.IntegrableOn
      (fun u => Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)) (Set.Ioo (0 : ℝ) 1) volume :=
    MeasureTheory.Integrable.add h_const_int integrableOn_sqrt_neg_log
  -- Integrability of LHS: we use Integrable.mono' with the bound on Ioo 0 1
  have h_lhs_int : MeasureTheory.IntegrableOn
      (fun u => Real.sqrt (Real.log (1 + 2 / u))) (Set.Ioo (0 : ℝ) 1) volume := by
    apply MeasureTheory.Integrable.mono' h_rhs_int
    · -- AEStronglyMeasurable on the restricted measure
      apply Measurable.aestronglyMeasurable
      apply Measurable.sqrt
      apply Measurable.log
      apply Measurable.add measurable_const
      apply Measurable.div measurable_const measurable_id
    · -- The bound holds ae on Ioo 0 1 with respect to the restricted measure
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact h_pointwise u hu
  have h_le : ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log (1 + 2 / u)) ≤
      ∫ u in Set.Ioo (0 : ℝ) 1, (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)) := by
    apply MeasureTheory.setIntegral_mono_on h_lhs_int h_rhs_int measurableSet_Ioo
    intro u hu
    exact h_pointwise u hu
  -- Now split the integral on the RHS
  have h_split : ∫ u in Set.Ioo (0 : ℝ) 1, (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)) =
      (∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log 3)) +
      ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (-Real.log u) :=
    MeasureTheory.integral_add h_const_int integrableOn_sqrt_neg_log
  -- Evaluate the first integral: ∫ √(log 3) du over Ioo 0 1 = √(log 3) * measure(Ioo 0 1) = √(log 3)
  have h_const : ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log 3) = Real.sqrt (Real.log 3) := by
    rw [MeasureTheory.setIntegral_const]
    -- Need to show: volume.real (Set.Ioo 0 1) • √(log 3) = √(log 3)
    -- This is: (volume (Set.Ioo 0 1)).toReal • √(log 3) = √(log 3)
    have h_meas_real : volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by
      simp only [MeasureTheory.Measure.real, Real.volume_Ioo]
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 0)]
      norm_num
    rw [h_meas_real, one_smul]
  -- Combine the results
  calc ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log (1 + 2 / u))
      ≤ ∫ u in Set.Ioo (0 : ℝ) 1, (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)) := h_le
      _ = (∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (Real.log 3)) +
          ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (-Real.log u) := h_split
      _ = Real.sqrt (Real.log 3) + ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (-Real.log u) := by
          rw [h_const]
      _ = Real.sqrt (Real.log 3) + Real.sqrt Real.pi / 2 := by
          rw [integral_sqrt_neg_log_Ioo]
