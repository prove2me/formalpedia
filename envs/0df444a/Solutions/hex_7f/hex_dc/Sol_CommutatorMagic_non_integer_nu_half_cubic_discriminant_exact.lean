-- Prove2me | solution 1 for CommutatorMagic.non_integer_nu_half_cubic_discriminant_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:40:29.793163+00:00
-- url     : https://prove2.me/submissions/69e19857-8161-4bee-a32b-06f4a04457d8

import Mathlib.Tactic

theorem solution :
    (72 : Int) * 72 * 90 * 90 - 4 * 16 * 90 * 90 * 90 - 4 * 72 * 72 * 72 * 35 - 27 * 16 * 16 * 35 * 35 + 18 * 16 * 72 * 90 * 35 = -69120 := by norm_num
