-- Prove2me | solution 1 for QuantumImmunology.T13_noncommutativity_indestructible
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:31:15.117749+00:00
-- url     : https://prove2.me/submissions/21383136-e0cb-4546-8873-0930fdd67016

import Mathlib.Tactic
theorem solution (I2 dr ds : Int)
    (hI : 0 < I2) (hr : 0 < dr) (hs : 0 < ds) :
    0 < I2 * dr * ds := by positivity
