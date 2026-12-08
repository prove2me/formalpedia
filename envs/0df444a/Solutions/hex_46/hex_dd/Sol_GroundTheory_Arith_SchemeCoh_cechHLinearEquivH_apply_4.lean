-- Prove2me | solution 4 for GroundTheory.Arith.SchemeCoh.cechHLinearEquivH_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:00.144986+00:00
-- url     : https://prove2.me/submissions/d7f621f3-a913-452b-bd7c-f8cb8f94bc39

import Mathlib
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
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
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian AlgebraicGeometry
universe w w' u
variable {X : TopCat.{u}}
variable {X : Scheme.{u}}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})] {ι : Type w}
  (U : ι → X.Opens) (hU : iSup U = ⊤)
  (hUaff : ∀ (n : ℕ) (i : Fin (n + 1) → ι), IsAffineOpen (⨅ a, U (i a)))
variable (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
theorem solution (F : X.Modules) [F.IsQuasicoherent] (n : ℕ)
    (x : cechH (modulesAb F).obj U n) :
    cechHLinearEquivH U hU hUaff A F n x = cechHAddEquivH U hU hUaff F n x := by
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
  | (try unfold cechHLinearEquivH; try unfold cechHAddEquivH; first | rfl | simp_all | ring | omega | grind | aesop)
