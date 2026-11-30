-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.improves_v1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:15.243151+00:00
-- url     : https://prove2.me/submissions/fef4a7dc-e0db-4d7c-a155-5858d5cba758

import Mathlib

set_option autoImplicit false

open Filter Topology in
theorem solution (ε : ℝ) (hε : 1 / 4 < ε) (e : ℕ) :
    Tendsto (fun n : ℝ => n ^ (2 - ε) * Real.log n ^ e / n ^ (11 / 6 - ε / 3)) atTop (𝓝 0) := by
  have hpos : 0 < 2 * ε / 3 - 1 / 6 := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop (e : ℝ) hpos).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_natCast]
  have hsplit : x ^ (11 / 6 - ε / 3) = x ^ (2 - ε) * x ^ (2 * ε / 3 - 1 / 6) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have h1 : 0 < x ^ (2 - ε) := Real.rpow_pos_of_pos hx _
  have h2 : 0 < x ^ (2 * ε / 3 - 1 / 6) := Real.rpow_pos_of_pos hx _
  rw [hsplit]
  field_simp
