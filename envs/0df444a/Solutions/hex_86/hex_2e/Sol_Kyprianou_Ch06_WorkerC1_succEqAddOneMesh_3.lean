-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.succEqAddOneMesh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:04.081482+00:00
-- url     : https://prove2.me/submissions/36580744-7bd9-42b2-8ce9-43ebf24d5ca3

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : n.succ = n + 1 := by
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
