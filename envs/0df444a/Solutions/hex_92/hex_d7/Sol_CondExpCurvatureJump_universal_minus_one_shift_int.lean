-- Prove2me | solution 1 for CondExpCurvatureJump.universal_minus_one_shift_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:28:18.985864+00:00
-- url     : https://prove2.me/submissions/105c7f46-3220-4d17-959d-90cae4b5caf7

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (R : Int) :
    (3 + R) - (1 - R) = 2 * (1 + R) := by
  omega
