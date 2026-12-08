-- Prove2me | solution 3 for GroundTheory.Arith.SchemeCoh.actC_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:03.026569+00:00
-- url     : https://prove2.me/submissions/8bea982e-a62c-4f2f-a42c-23fc16f3fc7a

import Mathlib
import Definitions.hex_b3.hex_44.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ConsCompSuccAboveZero
import Definitions.hex_cd.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Cartan
import Definitions.hex_a9.hex_7d.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_LocalizingCech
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
open CategoryTheory Opposite TopologicalSpace
universe u
variable {X : TopCat.{u}} {P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}} {R : Type u} [CommRing R]
variable {D : R → Opens X} (A : LocalizingAction P D)
variable {ι : Type u} (U : ι → Opens X)
theorem solution (r : R) (n : ℕ) (σ : Cochain P U n) (i : Fin (n + 1) → ι) :
    actC A U r n σ i = A.act r _ (σ i) := by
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
  | (try unfold actC; try unfold A.act; first | rfl | simp_all | ring | omega | grind | aesop)
