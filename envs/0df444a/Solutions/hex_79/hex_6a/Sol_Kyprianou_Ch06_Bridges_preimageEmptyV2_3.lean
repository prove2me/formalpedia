-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.preimageEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:42.386628+00:00
-- url     : https://prove2.me/submissions/f453e516-e80a-4156-9872-d7a39e2f4318

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) :
    f ⁻¹' (∅ : Set β) = ∅ := by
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
