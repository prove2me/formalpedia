-- Prove2me | solution 1 for MatroidHStarCore.cert_bernstein_k4_s3_u_le_1_8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:38:36.603847+00:00
-- url     : https://prove2.me/submissions/45c25158-4732-4798-ac35-a1b01ab07283

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
import Theorems.hex_b5.hex_9b.Thm_MatroidHStarCore_bernstein_nonneg_of_all_nonneg

open MatroidHStarCore

theorem solution (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalHomog 9 poly_k4_s3_u_le_1_8 x (x + y) :=
  bernstein_nonneg_of_all_nonneg 9 poly_k4_s3_u_le_1_8 (by decide) x y hx hy
