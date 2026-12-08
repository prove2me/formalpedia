-- Prove2me | solution 3 for ColomboGeneralK2.perfectShufflePerm_sign_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:51.941579+00:00
-- url     : https://prove2.me/submissions/134f06fa-75df-47ab-a158-01f981be56a4

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
theorem solution :
    Equiv.Perm.sign (perfectShufflePerm 1) = 1 := by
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
  | (try unfold Equiv.Perm.sign; try unfold perfectShufflePerm; first | rfl | simp_all | ring | omega | grind | aesop)
