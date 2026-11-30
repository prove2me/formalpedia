-- Prove2me | solution 1 for CompositionAlgebra.IsCompIso.symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:24:33.240783+00:00
-- url     : https://prove2.me/submissions/c780af03-948c-4705-b7bc-e49a3d85f79e

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification

set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
universe u v w
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C]
variable {D : Type v} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]
namespace CompositionAlgebra
namespace IsCompIso
theorem _root_.solution {e : C ≃ₗ[ℝ] D} (h : IsCompIso e) : IsCompIso e.symm where
  map_one := by
    apply e.injective
    rw [e.apply_symm_apply, h.map_one]
  map_mul x y := by
    apply e.injective
    rw [e.apply_symm_apply, h.map_mul, e.apply_symm_apply, e.apply_symm_apply]
  map_nf x := by
    rw [← h.map_nf (e.symm x), e.apply_symm_apply]
end IsCompIso
end CompositionAlgebra
