-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.freeSheafHomAddEquiv_naturality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:21:58.971257+00:00
-- url     : https://prove2.me/submissions/71ea29d5-9a6a-4ff1-b02c-b1e2823fce91

import Mathlib
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory Limits Opposite Abelian
universe w' v u
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{v}]
theorem solution (U : C) {F G : Sheaf J AddCommGrpCat.{v}}
    (g : freeSheaf J U ⟶ F) (φ : F ⟶ G) :
    freeSheafHomAddEquiv U G (g ≫ φ) = φ.hom.app (op U) (freeSheafHomAddEquiv U F g) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
