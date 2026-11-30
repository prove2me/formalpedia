-- Prove2me | solution 1 for CompositionAlgebra.herm_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:59.681631+00:00
-- url     : https://prove2.me/submissions/b3fa0dbc-ea86-4be5-b2e0-7de8924d095d

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]
namespace CompositionAlgebra
theorem _root_.solution (A : HermMat ι C) (i j : ι) :
    (A : Matrix ι ι C) j i = cstar ((A : Matrix ι ι C) i j) := A.2 i j
end CompositionAlgebra
