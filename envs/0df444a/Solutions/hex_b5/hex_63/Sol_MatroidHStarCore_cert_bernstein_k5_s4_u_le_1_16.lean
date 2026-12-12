-- Prove2me | solution 1 for MatroidHStarCore.cert_bernstein_k5_s4_u_le_1_16
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:39:20.897513+00:00
-- url     : https://prove2.me/submissions/8274c90b-5162-4bc6-84b2-c5a1c1ccbf64

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
import Theorems.hex_b5.hex_9b.Thm_MatroidHStarCore_bernstein_nonneg_of_all_nonneg

open MatroidHStarCore

theorem solution (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalHomog 12 poly_k5_s4_u_le_1_16 x (x + y) :=
  bernstein_nonneg_of_all_nonneg 12 poly_k5_s4_u_le_1_16 (by decide) x y hx hy
