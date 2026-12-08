-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.interEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:29.90983+00:00
-- url     : https://prove2.me/submissions/827a9327-cb93-4073-b3b3-45d8dfab811b

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S ∩ (∅ : Set α) = ∅ := by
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
