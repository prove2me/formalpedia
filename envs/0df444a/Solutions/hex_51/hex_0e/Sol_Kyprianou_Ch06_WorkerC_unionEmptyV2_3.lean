-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC.unionEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:30.191495+00:00
-- url     : https://prove2.me/submissions/7f7bb6ea-0abd-4117-a282-32e359f0147c

import Mathlib
set_option autoImplicit false
theorem solution
    {alpha : Type} (s : Set alpha) : s ∪ ∅ = s := by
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
