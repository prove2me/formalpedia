-- Prove2me | solution 1 for CompositionAlgebra.CD.mul_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:11.484767+00:00
-- url     : https://prove2.me/submissions/2464a52b-49d0-488f-b79f-3f4f376f4352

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
namespace CompositionAlgebra.CD
theorem _root_.solution (a b c d : D) :
    mk a b * mk c d = mk (a * c - cstar d * b) (d * a + b * cstar c) := rfl
end CompositionAlgebra.CD
