-- Prove2me | solution 1 for FollowCustomers.SmallCost.eq_xiii
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T02:49:55.812095+00:00
-- url     : https://prove2.me/submissions/a20ca275-08bd-44ea-9017-57dd8895c1a6

import Mathlib
import Definitions.hex_3e.hex_cc.Def_FollowCustomers_SmallCost_Model
open Filter Topology FollowCustomers.SmallCost

theorem solution (P : Params) (K xl xs : ℝ) (hP : P.Standing)
    (hx : EqX P K xl xs) (hxi : EqXI P K xl xs) (hne : pstar P xs ≠ plow P xl) :
    (Gf P xl xs - 1) / (pstar P xs - plow P xl)
        * (plow P xl ^ 2 + pstar P xs ^ 2 - 2 + 16 * P.δ ^ 2 / (9 * lam P ^ 2))
      + 4 * P.δ / (3 * lam P) * (Gf P xl xs + 1) = 0 := by
  have hd : pstar P xs - plow P xl ≠ 0 := sub_ne_zero.mpr hne
  unfold EqX at hx
  unfold EqXI at hxi
  have key : (Gf P xl xs - 1) * (plow P xl ^ 2 + pstar P xs ^ 2 - 2 + 16 * P.δ ^ 2 / (9 * lam P ^ 2))
      + 4 * P.δ / (3 * lam P) * (Gf P xl xs + 1) * (pstar P xs - plow P xl) = 0 := by
    linear_combination hx + hxi
  rw [div_mul_eq_mul_div, div_add' _ _ _ hd, div_eq_zero_iff]
  left
  linarith [key]
