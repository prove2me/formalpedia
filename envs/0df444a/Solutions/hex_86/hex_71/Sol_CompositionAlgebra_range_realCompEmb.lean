-- Prove2me | solution 1 for CompositionAlgebra.range_realCompEmb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:57:05.410848+00:00
-- url     : https://prove2.me/submissions/7456cc09-3848-4a29-97b9-202f0fb5ce75

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Theorems.hex_72.hex_d9.Thm_CompositionAlgebra_IsCompIso_symm

set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
namespace CompositionAlgebra
theorem _root_.solution :
    LinearMap.range (realCompEmb (C := C)).toLinearMap = Submodule.span ℝ {(1 : C)} :=
  (LinearMap.span_singleton_eq_range ℝ C 1).symm
end CompositionAlgebra
