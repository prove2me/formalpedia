-- Prove2me | solution 2 for WorkbookSource.problem_7972
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:25:12.624825+00:00
-- url     : https://prove2.me/submissions/d23191f9-a41d-4f22-b089-9d33b6e249af

import Mathlib
open Real Nat
theorem solution (a b c x y z: ℝ) : (a ^ 2 + x ^ 2) * (b ^ 2 + y ^ 2) * (c ^ 2 + z ^ 2) = (a * y * z + b * x * z + c * x * y - a * b * c) ^ 2 + (x * b * c + y * a * c + z * a * b - x * y * z) ^ 2 := by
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
