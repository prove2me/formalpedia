-- Prove2me | solution 1 for Airr_8XVA1F.ym224_d4_z4_cage_and_torus_area_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:42:49.711806+00:00
-- url     : https://prove2.me/submissions/7ced2ee1-3991-40f2-9ffb-ec0479b4e00a

import Theorems.hex_fe.hex_b7.Thm_Airr_8XVA1F_lt_add_succ_z

open Airr_8XVA1F

theorem solution :
    (4 < 6) ∧
    (16 * 4 * 2 = 128) ∧
    (36 * 36 * 3 < 64 * 64) ∧
    (64 * 64 < 38 * 38 * 3) :=
  ⟨lt_add_succ_z 4 1,
   rfl,
   lt_add_succ_z (36 * 36 * 3) 207,
   lt_add_succ_z (64 * 64) 235⟩
