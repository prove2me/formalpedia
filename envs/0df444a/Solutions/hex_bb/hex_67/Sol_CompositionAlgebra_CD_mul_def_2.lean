-- Prove2me | solution 2 for CompositionAlgebra.CD.mul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:53:57.832884+00:00
-- url     : https://prove2.me/submissions/2b8fc2b2-c7f6-4aa7-b83c-1f6647d8f897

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
  rfl
