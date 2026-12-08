-- Prove2me | solution 2 for WorkbookSource.problem_50759
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:05.784735+00:00
-- url     : https://prove2.me/submissions/8133e439-ae2d-4671-a249-013def01c3a6

import Mathlib
open Real Nat
theorem solution :
  Finset.card (Finset.filter (λ x => Even x) (Finset.range 117)) = 59 := by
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
