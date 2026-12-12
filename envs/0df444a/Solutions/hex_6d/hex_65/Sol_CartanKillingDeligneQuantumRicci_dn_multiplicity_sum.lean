-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.dn_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:28:17.684958+00:00
-- url     : https://prove2.me/submissions/953dd5a3-9303-47d8-8c96-9e2f72008605

import Mathlib

theorem solution (n : Int) :
    1 + 1 + (n - 2) + (n - 3) + (n - 2) + (n - 3) = 4 * (n - 2) := by ring
