-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.imageEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:42.264753+00:00
-- url     : https://prove2.me/submissions/c7e96458-d115-4f9e-bafe-b4a9c480ab12

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) :
    f '' (∅ : Set α) = ∅ := by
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
