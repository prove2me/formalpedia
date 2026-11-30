-- Prove2me | solution 1 for CompositionAlgebra.CompEmb.toEquiv_isCompIso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:23:32.383593+00:00
-- url     : https://prove2.me/submissions/dd3d6f1b-8419-4b85-ab05-15c39f142ef2

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification

set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
universe u v w
open CompositionAlgebra.CompEmb
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
variable {D : Type v} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]
variable {E : Type w} [NonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
  [CompositionAlgebra E]
omit [Nontrivial C]
namespace CompositionAlgebra.CompEmb
theorem _root_.solution (f : CompEmb D C) (h : LinearMap.range f.toLinearMap = ⊤) :
    IsCompIso (f.toEquiv h) where
  map_one := f.map_one
  map_mul := f.map_mul
  map_nf := f.map_nf
end CompositionAlgebra.CompEmb
