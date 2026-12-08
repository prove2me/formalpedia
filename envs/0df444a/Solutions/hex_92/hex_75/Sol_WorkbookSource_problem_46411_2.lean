-- Prove2me | solution 2 for WorkbookSource.problem_46411
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:14.007245+00:00
-- url     : https://prove2.me/submissions/17859761-2c40-47d3-9ab3-4904d6e2a354

import Mathlib
open Real Nat
theorem solution (x : ℕ) (hx: x = 5) : Real.sqrt (96 * 98 - 71 * 73) = 65 := by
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
