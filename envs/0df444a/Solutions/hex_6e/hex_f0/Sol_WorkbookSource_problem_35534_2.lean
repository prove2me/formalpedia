-- Prove2me | solution 2 for WorkbookSource.problem_35534
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:23.284354+00:00
-- url     : https://prove2.me/submissions/39a9bc3d-6c33-43ec-b2e8-d74fda2562cb

import Mathlib
open Real Nat
theorem solution (h₁ : π / 2 * 1 = π / 2) : π / 2 * (1 + 1) = π := by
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
