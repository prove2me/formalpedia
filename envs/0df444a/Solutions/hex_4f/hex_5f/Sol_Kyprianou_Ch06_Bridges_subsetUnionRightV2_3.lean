-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.subsetUnionRightV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:38.847459+00:00
-- url     : https://prove2.me/submissions/b0c6853b-6adb-4787-9713-6363a59fccf1

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : T ⊆ S ∪ T := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
