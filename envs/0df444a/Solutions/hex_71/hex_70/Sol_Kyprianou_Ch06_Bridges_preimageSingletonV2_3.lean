-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.preimageSingletonV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:56.833534+00:00
-- url     : https://prove2.me/submissions/afd4ea1b-c605-4857-89fa-1628484cdd92

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (b : β) :
    f ⁻¹' {b} = {a | f a = b} := by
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
