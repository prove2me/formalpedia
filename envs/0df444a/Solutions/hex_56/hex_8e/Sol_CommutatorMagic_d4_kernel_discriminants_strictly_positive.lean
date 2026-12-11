-- Prove2me | solution 1 for CommutatorMagic.d4_kernel_discriminants_strictly_positive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:40:33.028473+00:00
-- url     : https://prove2.me/submissions/ccb73fd7-e083-4242-81c7-51334327ece9

import Mathlib.Tactic

theorem solution :
    (12 : Int) * 12 - 4 * 1 = 140 ∧
    (48 : Int) * 48 - 4 * 3 * 25 = 2004 ∧
    (8 : Int) * 8 * 5 - 4 * 2 = 312 := by norm_num
