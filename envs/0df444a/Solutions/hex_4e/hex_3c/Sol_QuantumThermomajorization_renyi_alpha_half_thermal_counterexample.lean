-- Prove2me | solution 1 for QuantumThermomajorization.renyi_alpha_half_thermal_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:31:30.949269+00:00
-- url     : https://prove2.me/submissions/0a592865-c383-453e-8533-fee4fa20186e

import Mathlib
theorem solution :
    (4 * 4 + 3 * 1 = 19) ∧
    (16 < 19) ∧
    (4 * 20 = 5 * 16) := by norm_num
