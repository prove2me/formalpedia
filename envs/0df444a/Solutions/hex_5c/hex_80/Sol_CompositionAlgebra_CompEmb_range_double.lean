-- Prove2me | solution 1 for CompositionAlgebra.CompEmb.range_double
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:23:46.262861+00:00
-- url     : https://prove2.me/submissions/ac4d9b60-f6c7-4efc-8d26-d79b32315c19

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Theorems.hex_83.hex_09.Thm_CompositionAlgebra_mem_double_iff
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
attribute [local ext] Octonion.ext



set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
open CompositionAlgebra.CompEmb
universe u v
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
variable {D : Type v} [Ring D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D]
variable (f : CompEmb D C) {u : C}
  (hu : ∀ a ∈ LinearMap.range f.toLinearMap, ip u a = 0) (hnu : nf u = 1)
include hu hnu
namespace CompositionAlgebra.CompEmb
theorem _root_.solution :
    LinearMap.range (f.double hu hnu).toLinearMap
      = _root_.CompositionAlgebra.double (LinearMap.range f.toLinearMap) u := by
  ext x
  rw [mem_double_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨f.toLinearMap y.fst, ⟨y.fst, rfl⟩, f.toLinearMap y.snd, ⟨y.snd, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨p, rfl⟩, b, ⟨q, rfl⟩, rfl⟩
    exact ⟨CD.mk p q, rfl⟩
end CompositionAlgebra.CompEmb
