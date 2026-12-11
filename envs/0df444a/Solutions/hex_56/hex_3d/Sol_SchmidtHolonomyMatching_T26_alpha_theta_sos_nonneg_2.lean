-- Prove2me | solution 2 for SchmidtHolonomyMatching.T26_alpha_theta_sos_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:38:23.438256+00:00
-- url     : https://prove2.me/submissions/d51f9fc8-1337-4405-9437-51867b00306d

import Theorems.hex_ad.hex_99.Thm_SchmidtHolonomyMatching_mul_nonneg_three
import Theorems.hex_a1.hex_dd.Thm_SchmidtHolonomyMatching_sq_nonneg_int

open SchmidtHolonomyMatching

theorem solution (m t : Int) (hm : 0 ≤ m) :
    0 ≤ m * ((1 - t) * (1 - t)) * ((m * t - 1) * (m * t - 1)) :=
  mul_nonneg_three m ((1 - t) * (1 - t)) ((m * t - 1) * (m * t - 1))
    hm (sq_nonneg_int (1 - t)) (sq_nonneg_int (m * t - 1))
