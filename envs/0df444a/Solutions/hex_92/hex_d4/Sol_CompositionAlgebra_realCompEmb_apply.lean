-- Prove2me | solution 1 for CompositionAlgebra.realCompEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:23:19.410191+00:00
-- url     : https://prove2.me/submissions/5bbd6d91-c60f-471a-84e6-579a286fa456

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification

set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
namespace CompositionAlgebra
theorem _root_.solution (x : ℝ) :
    (realCompEmb (C := C)).toLinearMap x = x • (1 : C) := rfl
end CompositionAlgebra
