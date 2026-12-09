-- Prove2me | solution 1 for Airr_8XVA1F.ym224_d4_vortex_amplification_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:43:22.806993+00:00
-- url     : https://prove2.me/submissions/68221e08-1f49-43be-8586-a12af351d8c1

import Theorems.hex_fe.hex_b7.Thm_Airr_8XVA1F_lt_add_succ_z

open Airr_8XVA1F

theorem solution :
    (23094 * 23094 * 3 < 16 * 10000 * 10000) ∧
    (16 * 10000 * 10000 < 23095 * 23095 * 3) :=
  ⟨lt_add_succ_z (23094 * 23094 * 3) 1491,
   lt_add_succ_z (16 * 10000 * 10000) 137074⟩
