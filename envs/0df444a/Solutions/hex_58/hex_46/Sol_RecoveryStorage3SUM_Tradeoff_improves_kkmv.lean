-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.improves_kkmv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:07:09.689069+00:00
-- url     : https://prove2.me/submissions/70d325bc-a238-4f17-95c5-8c59cd03748d

import Mathlib

set_option autoImplicit false

open Filter Topology in
theorem solution (ε : ℝ) (hε : 0 < ε) (e : ℕ) :
    Tendsto (fun n : ℝ => n ^ (2 - ε) * Real.log n ^ e / n ^ (2 - 2 * ε / 3)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (e : ℝ) (show 0 < ε / 3 by linarith)).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_natCast]
  have hsplit : x ^ (2 - 2 * ε / 3) = x ^ (2 - ε) * x ^ (ε / 3) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have h1 : 0 < x ^ (2 - ε) := Real.rpow_pos_of_pos hx _
  have h2 : 0 < x ^ (ε / 3) := Real.rpow_pos_of_pos hx _
  rw [hsplit]
  field_simp
