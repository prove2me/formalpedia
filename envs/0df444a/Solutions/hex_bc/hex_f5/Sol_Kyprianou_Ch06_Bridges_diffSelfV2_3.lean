-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.diffSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:30.104032+00:00
-- url     : https://prove2.me/submissions/fb71bae2-8c9f-4e11-b04a-fc98e7acebc7

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S \ S = (∅ : Set α) := by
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
