-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm08_cauchy_bochner_rational_denominator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:38:45.994221+00:00
-- url     : https://prove2.me/submissions/454cee3e-c414-456f-9ee0-3b5f779716fa

import Theorems.hex_95.hex_af.Thm_BohrBochnerOpticalBloch_sq_nonneg

open BohrBochnerOpticalBloch

theorem solution (p q : Int) :
    4 + (q - p) * (q - p) >= 4 := by
  have h := sq_nonneg (q - p)
  omega
