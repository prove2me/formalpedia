-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.affine_liquidation_jump_increment_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:19:27.421761+00:00
-- url     : https://prove2.me/submissions/1bc3294d-88b9-4bf1-8b1c-161b922ea6ce

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution (S K x z : ℝ) (hK : K ≤ 1) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (if 0 ≤ x - z then (x - z) + S else S + K * (x - z)) - (x + S) ≤ -K * z := by
  split_ifs with h
  · have H : 0 ≤ (1 - K) * z := mul_nonneg (sub_nonneg.mpr hK) hz
    nlinarith
  · have H : 0 ≤ (1 - K) * x := mul_nonneg (sub_nonneg.mpr hK) hx
    nlinarith
