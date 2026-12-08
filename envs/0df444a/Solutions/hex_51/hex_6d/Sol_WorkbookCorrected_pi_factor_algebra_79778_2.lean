-- Prove2me | solution 2 for WorkbookCorrected.pi_factor_algebra_79778
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:41.540361+00:00
-- url     : https://prove2.me/submissions/2b7a6aed-cfb4-4873-8705-21ff06bb423c

import Mathlib
theorem solution (a : ℝ) : a^2 * (1 - Real.pi / 4) = a^2 - a^2 * Real.pi / 4 := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
