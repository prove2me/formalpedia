-- Prove2me | solution 1 for FeigeMatrix.block_frobenius_positive_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:25:18.616995+00:00
-- url     : https://prove2.me/submissions/3afa4c43-9d6c-4254-8a2c-eecd716ce663

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (d n L : Nat) (hgt : (n - 1) * (n - 1) * d < (L - d) * (L - d)) :
    0 < (L - d) * (L - d) - (n - 1) * (n - 1) * d := by
  omega
