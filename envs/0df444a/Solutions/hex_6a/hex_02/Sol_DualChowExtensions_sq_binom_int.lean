-- Prove2me | solution 1 for DualChowExtensions.sq_binom_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:10:05.21512+00:00
-- url     : https://prove2.me/submissions/03cde3c0-2fb1-409e-a69d-f6388a499307

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open DualChowExtensions

theorem solution (A B x y : Int) :
    (A * x + B * y) * (A * x + B * y)
    = (A * A) * (x * x) + (2 * A * B) * (x * y) + (B * B) * (y * y) := by ring
