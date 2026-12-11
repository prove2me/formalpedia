-- Prove2me | solution 1 for CommutatorMagic.householder_exact_disc_floor_2_over_2025
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:40:31.574384+00:00
-- url     : https://prove2.me/submissions/838a5ad2-96f8-42d0-8f33-2394434434fe

import Mathlib.Tactic

theorem solution :
    (16 : Int) * 9 - 142 = 2 ∧ 225 * 9 = 2025 := by norm_num
