-- Prove2me | solution 1 for YmActionUniversality.riccati_discriminant_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:47:57.563834+00:00
-- url     : https://prove2.me/submissions/f31a0b25-819f-45f5-baf3-1d43bdb6b9be

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
import Mathlib.Tactic.Ring

open YmActionUniversality

theorem solution (n : Nat) :
    (2 * n + 1) * (2 * n + 3) + 1 = 4 * (n + 1) * (n + 1) := by ring
