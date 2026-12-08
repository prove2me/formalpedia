-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.mulOneRealTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.30687+00:00
-- url     : https://prove2.me/submissions/d6ea870d-8d93-4c6f-8e66-c80040823b3b

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a * 1 = a := by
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
