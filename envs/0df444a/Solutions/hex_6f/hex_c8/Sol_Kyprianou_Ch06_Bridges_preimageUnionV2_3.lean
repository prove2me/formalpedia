-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.preimageUnionV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:07.077514+00:00
-- url     : https://prove2.me/submissions/56ac30ce-198f-460a-8b47-b03c6a8dbea9

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (s t : Set β) :
    f ⁻¹' (s ∪ t) = f ⁻¹' s ∪ f ⁻¹' t := by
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
