-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.subsetUnionLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:39.459912+00:00
-- url     : https://prove2.me/submissions/3e129cbf-8160-4739-97f4-2eb4bc5a19ad

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : S ⊆ S ∪ T := by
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
