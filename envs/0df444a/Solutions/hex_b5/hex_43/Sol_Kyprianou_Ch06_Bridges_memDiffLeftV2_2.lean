-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.memDiffLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:42.092179+00:00
-- url     : https://prove2.me/submissions/12caa181-8842-4b14-86c9-666031ff30c1

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) (a : α) (h : a ∈ S \ T) : a ∈ S := by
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
