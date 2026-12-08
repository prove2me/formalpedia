-- Prove2me | solution 2 for ExternalTowerTest.averaging_plus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:43.15948+00:00
-- url     : https://prove2.me/submissions/49c29d1e-9796-4036-bc63-a67c18d915f6

import Mathlib
open Filter Topology
theorem solution (k : ℕ) :
    ((1 + (2 : ℝ)^k)/2) = (3/4 : ℝ)*((1 + (2 : ℝ)^(k+1))/2) + (1/4 : ℝ)*((1 - (2 : ℝ)^(k+1))/2) := by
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
