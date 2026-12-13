-- Prove2me | solution 3 for CompositionAlgebra.CD.mul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:23.191972+00:00
-- url     : https://prove2.me/submissions/c1df858b-1827-4e8a-94fe-b3002bf7a434

import Mathlib
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
universe u
open CompositionAlgebra.CD
variable {D : Type u} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
variable [CompositionAlgebra D]
theorem solution (a b c d : D) :
    mk a b * mk c d = mk (a * c - cstar d * b) (d * a + b * cstar c) := by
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
  | (try unfold cstar; first | rfl | simp_all | ring | omega | grind | aesop)
