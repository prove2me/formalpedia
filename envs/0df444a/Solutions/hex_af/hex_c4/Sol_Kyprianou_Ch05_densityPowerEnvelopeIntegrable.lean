-- Prove2me | solution 1 for Kyprianou.Ch05.densityPowerEnvelopeIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:06:46.105801+00:00
-- url     : https://prove2.me/submissions/aca437e5-175a-4f64-9b48-d2d0210f7210

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

/-- A power with exponent greater than minus one is integrable. -/
theorem solution (q C : Real) (hq : q < 1) :
    IntegrableOn (fun y : Real => C*y^(-q)) (Ioc 0 1) := by
  have hi : IntervalIntegrable (fun y : Real => y^(-q)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact hi.1.const_mul C
