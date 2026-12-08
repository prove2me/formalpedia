-- Prove2me | solution 2 for WorkbookSource.problem_42097
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:27.149142+00:00
-- url     : https://prove2.me/submissions/6b8ae968-5ea4-49bf-af0a-8d1ca3308916

import Mathlib
open Real Nat
theorem solution (a b c : ℝ) : a^3 + b^3 + c^3 + a * b * (a + b) + b * c * (b + c) + c * a * (c + a) = (a^2 + b^2 + c^2) * (a + b + c) := by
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
