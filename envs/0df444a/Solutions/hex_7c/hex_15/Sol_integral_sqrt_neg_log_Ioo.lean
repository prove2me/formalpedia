-- Prove2me | solution 1 for integral_sqrt_neg_log_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:41:46.464326+00:00
-- url     : https://prove2.me/submissions/00cc8ea1-7792-45af-95c4-6e4b15c0dd74

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_9f.hex_09.Thm_integral_sqrt_mul_exp_neg_Ioi

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution :
    ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (-Real.log u) =
    Real.sqrt Real.pi / 2 := by
  -- Use change of variables with f(t) = exp(-t) mapping Ioi 0 → Ioo 0 1
  -- f'(t) = -exp(-t), |f'(t)| = exp(-t)
  -- The formula: ∫_{image f s} g(u) du = ∫_s |f'(t)| * g(f(t)) dt
  have h_image : Set.image (fun t => Real.exp (-t)) (Set.Ioi 0) = Set.Ioo 0 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      constructor
      · exact Real.exp_pos _
      · rw [Real.exp_lt_one_iff]
        linarith
    · intro ⟨hu_pos, hu_lt⟩
      use -Real.log u
      constructor
      · rw [neg_pos, Real.log_neg_iff hu_pos]
        exact hu_lt
      · rw [neg_neg, Real.exp_log hu_pos]
  rw [← h_image]
  -- Now apply change of variables
  have hmeas : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t => Real.exp (-t))
      (-Real.exp (-x)) (Set.Ioi 0) x := by
    intro x _
    have : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa [mul_comm] using (hasDerivAt_neg x).exp
    exact this.hasDerivWithinAt
  have hinj : Set.InjOn (fun t => Real.exp (-t)) (Set.Ioi 0) := by
    intro x hx y hy hxy
    simp only at hxy
    have := Real.exp_injective hxy
    linarith
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul hmeas
      (fun x hx => hderiv x hx) hinj (fun u => Real.sqrt (-Real.log u))]
  -- Now simplify the RHS
  have h_eq : ∀ t ∈ Set.Ioi (0 : ℝ), |-(Real.exp (-t))| • Real.sqrt (-Real.log (Real.exp (-t))) =
      Real.sqrt t * Real.exp (-t) := by
    intro t ht
    simp only [abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]
    rw [smul_eq_mul, mul_comm]
  have h_int_eq : ∫ x in Set.Ioi (0 : ℝ), |-(Real.exp (-x))| • Real.sqrt (-Real.log (Real.exp (-x))) =
      ∫ t in Set.Ioi (0 : ℝ), Real.sqrt t * Real.exp (-t) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    exact h_eq
  rw [h_int_eq]
  exact integral_sqrt_mul_exp_neg_Ioi
