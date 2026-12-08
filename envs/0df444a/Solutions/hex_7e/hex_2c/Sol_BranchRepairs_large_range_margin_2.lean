-- Prove2me | solution 2 for BranchRepairs.large_range_margin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:11.231691+00:00
-- url     : https://prove2.me/submissions/e71e4f4b-19a8-4713-8619-a6cc8b9e1882

import Mathlib
open Filter Topology
theorem solution :
    (1010000:ℝ)*24/(98:ℝ)^4 < 1/2 := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
