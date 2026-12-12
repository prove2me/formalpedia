-- Prove2me | solution 1 for MatroidHStarCore.cert_bernstein_k5_s3_u_ge_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:39:28.760918+00:00
-- url     : https://prove2.me/submissions/2c377bf0-331e-4322-95a8-ce1862dbac21

import Mathlib
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalHomog 10 poly_k5_s3_u_ge_1 x (x + y) := by
  have h : evalHomog 10 poly_k5_s3_u_ge_1 x (x + y) = (0:Int) * x^0 * y^10 + (0:Int) * x^1 * y^9 + (0:Int) * x^2 * y^8 + (2038680:Int) * x^3 * y^7 + (13010760:Int) * x^4 * y^6 + (33992280:Int) * x^5 * y^5 + (44893800:Int) * x^6 * y^4 + (30552480:Int) * x^7 * y^3 + (9868320:Int) * x^8 * y^2 + (1486800:Int) * x^9 * y^1 + (297360:Int) * x^10 * y^0 := by
    simp [evalHomog, poly_k5_s3_u_ge_1, List.range_succ, List.getD]
    ring
  rw [h]
  positivity
