-- Prove2me | solution 1 for DualChowExtensions.coloop_paving_sw_base_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:10:46.633012+00:00
-- url     : https://prove2.me/submissions/f6fb1a15-51bc-4e38-9ff1-dba23fd77941

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Mathlib.Tactic.Ring

open DualChowExtensions

theorem solution (Φj φj Φjp φjp : Int) :
    (Φjp - φjp) * Φj + (Φj - φj) * (Φj - φj - Φjp)
    = (Φj - φj) * (Φj - φj) + (φj * Φjp - Φj * φjp) := by ring
