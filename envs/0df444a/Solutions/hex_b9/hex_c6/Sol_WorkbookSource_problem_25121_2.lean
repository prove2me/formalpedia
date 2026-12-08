-- Prove2me | solution 2 for WorkbookSource.problem_25121
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:06.839482+00:00
-- url     : https://prove2.me/submissions/3a9d2025-343c-49d8-9e35-b9bb0dfaebfb

import Mathlib
open Real Nat
theorem solution :
  1023 = (2^5 - 1) * (2^5 + 1) := by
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
