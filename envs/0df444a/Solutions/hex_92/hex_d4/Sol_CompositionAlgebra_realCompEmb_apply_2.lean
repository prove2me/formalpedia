-- Prove2me | solution 2 for CompositionAlgebra.realCompEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:08.128699+00:00
-- url     : https://prove2.me/submissions/9b6bf0db-2381-47ca-8d00-d6eab1592192

import Mathlib
import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
theorem solution (x : ℝ) :
    (realCompEmb (C := C)).toLinearMap x = x • (1 : C) := by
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
