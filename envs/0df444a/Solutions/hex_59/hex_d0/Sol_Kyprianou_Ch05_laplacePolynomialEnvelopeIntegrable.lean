-- Prove2me | solution 1 for Kyprianou.Ch05.laplacePolynomialEnvelopeIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:26:53.085824+00:00
-- url     : https://prove2.me/submissions/0b5aa046-2026-481a-b2b8-525ade64a3b5

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

/-- The majorant is a sum of two Gamma-integrable functions. -/
theorem solution (p : Real) (hp : 0 ≤ p) :
    IntegrableOn (fun y : Real => Real.exp (-y)*(1+(2*y)^p)) (Ioi 0) := by
  have h : IntegrableOn (fun y : Real => y^p*Real.exp (-y)) (Ioi 0) := by
    simpa only [Real.rpow_one,neg_one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p) (b := 1)
        (by linarith) (by norm_num) (by norm_num))
  have hsum := (integrableOn_exp_neg_Ioi 0).add (h.const_mul ((2:Real)^p))
  apply hsum.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.mul_rpow (by norm_num : (0:Real) ≤ 2) (le_of_lt hy)]
  simp only [Pi.add_apply]
  ring
