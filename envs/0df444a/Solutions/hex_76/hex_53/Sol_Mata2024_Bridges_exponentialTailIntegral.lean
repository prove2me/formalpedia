-- Prove2me | solution 1 for Mata2024.Bridges.exponentialTailIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:36:56.537766+00:00
-- url     : https://prove2.me/submissions/ebedfe53-86dd-4a2b-9797-3cf07137cf22

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (q : ℝ) (hq : 0 < q) (u : ℝ) :
    (∫⁻ t in Ici u, ENNReal.ofReal (q * Real.exp (-q*t))) = ENNReal.ofReal (Real.exp (-q*u)) := by
  have hq' := neg_lt_zero.mpr hq
  have hI : IntegrableOn (fun t : ℝ => q*Real.exp (-q*t)) (Ioi u) :=
    (integrableOn_exp_mul_Ioi hq' u).const_mul q
  rw [← restrict_Ioi_eq_restrict_Ici,← ofReal_integral_eq_lintegral_ofReal hI,
    integral_const_mul,integral_exp_mul_Ioi hq' u]
  · congr 1
    field_simp [hq.ne']
  · exact Eventually.of_forall (fun t => mul_nonneg hq.le (Real.exp_nonneg _))
