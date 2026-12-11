-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm3_hadamard_c6_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:51:01.10355+00:00
-- url     : https://prove2.me/submissions/3b315a11-8dc1-4709-9622-cd8d19e05046

import Mathlib
import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution (d : Int) :
    -(d * d) + 3 * d * (d + 4) - 2 * (d + 2) * (d + 4) = -16 := by ring
