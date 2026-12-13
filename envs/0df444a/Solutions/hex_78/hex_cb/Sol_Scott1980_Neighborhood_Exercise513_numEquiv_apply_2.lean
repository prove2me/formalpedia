-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise513.numEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:21.001095+00:00
-- url     : https://prove2.me/submissions/9d795987-88d6-45c1-baa7-c7ac593e180b

import Mathlib.Logic.Equiv.Nat
import Mathlib.Order.Hom.Set
import Mathlib.Data.Set.Image
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise513
theorem solution (p : ℕ × ℕ) : numEquiv p = num p.1 p.2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold numEquiv; try unfold num; first | rfl | simp_all | ring | omega | grind | aesop)
