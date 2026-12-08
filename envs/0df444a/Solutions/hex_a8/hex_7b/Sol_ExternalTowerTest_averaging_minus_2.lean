-- Prove2me | solution 2 for ExternalTowerTest.averaging_minus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:43.174486+00:00
-- url     : https://prove2.me/submissions/8f3695d6-d428-45dd-93d1-1793ca8b3145

import Mathlib
open Filter Topology
theorem solution (k : ℕ) :
    ((1 - (2 : ℝ)^k)/2) = (1/4 : ℝ)*((1 + (2 : ℝ)^(k+1))/2) + (3/4 : ℝ)*((1 - (2 : ℝ)^(k+1))/2) := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
