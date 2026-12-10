-- Prove2me | solution 2 for Mata2024.Bridges.exponentialTailIntegral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:39:06.357546+00:00
-- url     : https://prove2.me/submissions/52cb20b7-d5cc-479e-b80f-67562bc3883a

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (q : ℝ) (hq : 0 < q) (u : ℝ) :
    (∫⁻ t in Ici u, ENNReal.ofReal (q * Real.exp (-q*t))) = ENNReal.ofReal (Real.exp (-q*u)) := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hint : IntegrableOn (fun t : ℝ => q * Real.exp (-q*t)) (Ioi u) := by
    have h := integrableOn_exp_mul_complex_Ioi (a := ((-q : ℝ) : ℂ)) (by simpa using neg_neg_of_pos hq) u
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (-q*t)) (Ioi u) := by
      have : Integrable (fun x : ℝ => RCLike.re (Complex.exp (((-q : ℝ) : ℂ) * (x : ℂ)))) (volume.restrict (Ioi u)) := h.re
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [RCLike.re_to_complex]
      rw [← Complex.ofReal_mul, Complex.exp_ofReal_re]
    exact h2.const_mul q
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun t => by positivity)]
  congr 1
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -q < 0)]
  field_simp
