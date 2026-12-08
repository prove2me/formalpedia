-- Prove2me | solution 2 for WorkbookSource.problem_24885
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:17.052259+00:00
-- url     : https://prove2.me/submissions/65590f17-f4b9-4643-aed2-38879656e973

import Mathlib
open Real Nat
theorem solution (x y : ℝ) : x^2 - 3*x*y - y^2 + (2*x^2 + 5*x*y - 4*y^2) = 3*x^2 + 2*x*y - 5*y^2 := by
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
