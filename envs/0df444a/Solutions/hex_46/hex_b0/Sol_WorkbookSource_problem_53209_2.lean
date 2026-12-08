-- Prove2me | solution 2 for WorkbookSource.problem_53209
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:06.371687+00:00
-- url     : https://prove2.me/submissions/52bcdb24-8738-4c11-b1ee-4ede9f3c35ff

import Mathlib
open Real Nat
theorem solution :
  7 * 333 - 1994 = 337 := by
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
