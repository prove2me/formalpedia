-- Prove2me | solution 1 for CondExpCurvatureJump.finite_theta_cayley_be_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:32:15.131494+00:00
-- url     : https://prove2.me/submissions/281f3b08-bb62-442a-a71c-5fa2c82ea73c

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution :
    (-12865 : Int) * 20 < (-3) * 80802 ∧
    (-715 : Int) * 8 < (-1) * 5202 := by
  omega
