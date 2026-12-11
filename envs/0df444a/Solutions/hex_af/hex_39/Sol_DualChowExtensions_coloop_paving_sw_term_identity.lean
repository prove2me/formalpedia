-- Prove2me | solution 1 for DualChowExtensions.coloop_paving_sw_term_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:10:47.576358+00:00
-- url     : https://prove2.me/submissions/7fe42c0e-8bfe-40ea-8dc9-3a2c0f6ceb4d

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Mathlib.Tactic.Ring

open DualChowExtensions

theorem solution (Φk φk Φj φj Φjp φjp : Int) :
    Φj * ((Φk - φk) * (Φj - φj - Φjp) + φk * (Φjp - φjp))
    = (Φk - φk) * (Φj - φj) * (Φj - Φjp)
      + Φjp * (φk * Φj - Φk * φj)
      + φk * (φj * Φjp - Φj * φjp) := by ring
