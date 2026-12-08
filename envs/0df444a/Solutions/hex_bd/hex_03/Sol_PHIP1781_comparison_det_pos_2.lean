-- Prove2me | solution 2 for PHIP1781.comparison_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:03.262923+00:00
-- url     : https://prove2.me/submissions/fe81c1db-fcce-4df1-b3ce-f303341a3d36

import Mathlib
open Filter Topology
theorem solution : 0 < Matrix.det (!![1, -(1/10); -(1/10), 2/5] : Matrix (Fin 2) (Fin 2) ℚ) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
