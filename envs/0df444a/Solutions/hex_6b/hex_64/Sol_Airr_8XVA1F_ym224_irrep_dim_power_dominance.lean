-- Prove2me | solution 1 for Airr_8XVA1F.ym224_irrep_dim_power_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:42:16.358468+00:00
-- url     : https://prove2.me/submissions/d1eb484e-e219-4abb-9966-5e08baa84881

import Theorems.hex_2b.hex_ed.Thm_Airr_8XVA1F_pow_ge_sq_z

open Airr_8XVA1F

theorem solution (d m : Nat) (hd : 1 ≤ d) :
    d * d ≤ d ^ (m + 2) :=
  pow_ge_sq_z d m hd
