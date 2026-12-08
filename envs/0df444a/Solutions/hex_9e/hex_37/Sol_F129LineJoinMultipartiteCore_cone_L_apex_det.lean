-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.cone_L_apex_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:46:43.048358+00:00
-- url     : https://prove2.me/submissions/49a58361-9bf9-4b32-bf50-0e9db2f70893

import Theorems.hex_f7.hex_25.Thm_F129LineJoinMultipartiteCore_cone_L_border_eval

open F129LineJoinMultipartiteCore

theorem solution (n r : Int) :
    (n + r - 1) * (r * (n + r)) - (-(r - 1) * (n + r)) * (-(n + r)) = n * (n + r) := by
  have h1 : (n + r - 1) * (r * (n + r)) = ((n + r - 1) * r) * (n + r) := by
    rw [Int.mul_assoc]
  have h2 : (-(r - 1) * (n + r)) * (-(n + r)) = ((r - 1) * (n + r)) * (n + r) := by
    have ha : -(r - 1) * (n + r) = -((r - 1) * (n + r)) := Int.neg_mul (r - 1) (n + r)
    rw [ha, Int.neg_mul_neg]
  have h3 : ((n + r - 1) * r) * (n + r) - ((r - 1) * (n + r)) * (n + r) =
      ((n + r - 1) * r - (r - 1) * (n + r)) * (n + r) := (Int.sub_mul _ _ _).symm
  rw [h1, h2, h3, cone_L_border_eval n r]
