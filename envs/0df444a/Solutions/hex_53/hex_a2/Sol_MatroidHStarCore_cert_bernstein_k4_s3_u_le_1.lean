-- Prove2me | solution 1 for MatroidHStarCore.cert_bernstein_k4_s3_u_le_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:38:20.037095+00:00
-- url     : https://prove2.me/submissions/b3d1e38b-f956-47e7-ad72-91c0bf054bca

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
import Theorems.hex_b5.hex_9b.Thm_MatroidHStarCore_bernstein_nonneg_of_all_nonneg

open MatroidHStarCore

theorem solution (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalHomog 9 poly_k4_s3_u_le_1 x (x + y) :=
  bernstein_nonneg_of_all_nonneg 9 poly_k4_s3_u_le_1 (by decide) x y hx hy
