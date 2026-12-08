-- Prove2me | solution 2 for WorkbookSource.problem_14402
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:05.60632+00:00
-- url     : https://prove2.me/submissions/76f28576-393c-42d1-8ce3-01204440a9d9

import Mathlib
open Real Nat
theorem solution : 1 * (23 + 4 * 5) = 43 := by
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
