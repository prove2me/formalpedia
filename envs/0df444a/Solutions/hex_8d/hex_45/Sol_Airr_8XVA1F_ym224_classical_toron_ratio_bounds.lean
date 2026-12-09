-- Prove2me | solution 1 for Airr_8XVA1F.ym224_classical_toron_ratio_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:43:06.343971+00:00
-- url     : https://prove2.me/submissions/45a7386c-0ccb-4ad6-84b3-722f972ecc79

import Theorems.hex_fe.hex_b7.Thm_Airr_8XVA1F_lt_add_succ_z

open Airr_8XVA1F

theorem solution :
    (16 * 2 < 38) ∧
    (38 * 42 < 16 * 100) ∧
    (16 * 100 < 38 * 43) :=
  ⟨lt_add_succ_z 32 5,
   lt_add_succ_z (38 * 42) 3,
   lt_add_succ_z 1600 33⟩
