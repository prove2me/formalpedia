-- Prove2me | solution 2 for CondExpCurvatureJump.reflection_pair_three_square_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:31:58.514355+00:00
-- url     : https://prove2.me/submissions/7a17900f-7a04-446e-9b1b-a3cc3fdf1cab

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW
import Theorems.hex_09.hex_41.Thm_CondExpCurvatureJump_sq_nonneg_int

open CondExpCurvatureJump

theorem solution (A1 A2 B1 B2 : Int) :
    0 ≤ 2 * ((A1 + A2) * (A1 + A2)) + (B1 - A1) * (B1 - A1) + (B2 - A2) * (B2 - A2) := by
  have h1 : 0 ≤ (A1 + A2) * (A1 + A2) := sq_nonneg_int _
  have h2 : 0 ≤ (B1 - A1) * (B1 - A1) := sq_nonneg_int _
  have h3 : 0 ≤ (B2 - A2) * (B2 - A2) := sq_nonneg_int _
  omega
