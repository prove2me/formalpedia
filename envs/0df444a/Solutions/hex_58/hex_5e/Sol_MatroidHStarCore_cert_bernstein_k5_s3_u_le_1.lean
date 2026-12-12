-- Prove2me | solution 1 for MatroidHStarCore.cert_bernstein_k5_s3_u_le_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:39:29.743729+00:00
-- url     : https://prove2.me/submissions/4690b081-ed25-4665-a69d-a84e9ea1ed5f

import Mathlib
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalHomog 10 poly_k5_s3_u_le_1 x (x + y) := by
  have h : evalHomog 10 poly_k5_s3_u_le_1 x (x + y) = (0:Int) * x^0 * y^10 + (0:Int) * x^1 * y^9 + (0:Int) * x^2 * y^8 + (1373400:Int) * x^3 * y^7 + (9613800:Int) * x^4 * y^6 + (22541400:Int) * x^5 * y^5 + (24539760:Int) * x^6 * y^4 + (16952040:Int) * x^7 * y^3 + (13665960:Int) * x^8 * y^2 + (1176840:Int) * x^9 * y^1 + (524160:Int) * x^10 * y^0 := by
    simp [evalHomog, poly_k5_s3_u_le_1, List.range_succ, List.getD]
    ring
  rw [h]
  positivity
