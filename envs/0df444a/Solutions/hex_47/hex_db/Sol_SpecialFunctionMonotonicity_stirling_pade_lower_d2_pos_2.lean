-- Prove2me | solution 2 for SpecialFunctionMonotonicity.stirling_pade_lower_d2_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:03:41.107085+00:00
-- url     : https://prove2.me/submissions/b4b0387e-34bb-429e-9b99-aaf652023146

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Theorems.hex_7d.hex_79.Thm_SpecialFunctionMonotonicity_pow_nonneg_int

open SpecialFunctionMonotonicity

theorem solution (x : Int) (hx : 0 ≤ x) :
    0 < 214650000 * x ^ 8 + 858600000 * x ^ 7 + 1324998000 * x ^ 6 + 969894000 * x ^ 5
        + 328881600 * x ^ 4 + 42973200 * x ^ 3 + 3110580 * x ^ 2 + 172980 * x + 29791 := by
  have h1 := pow_nonneg_int x hx 1
  have h2 := pow_nonneg_int x hx 2
  have h3 := pow_nonneg_int x hx 3
  have h4 := pow_nonneg_int x hx 4
  have h5 := pow_nonneg_int x hx 5
  have h6 := pow_nonneg_int x hx 6
  have h7 := pow_nonneg_int x hx 7
  have h8 := pow_nonneg_int x hx 8
  omega
