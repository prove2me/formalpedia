-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.cechHLinearEquivH_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:37:20.84216+00:00
-- url     : https://prove2.me/submissions/bc13e3df-c62d-4bdd-a069-3b2cd82ddb6e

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
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (F : X.Modules) [F.IsQuasicoherent] (n : ℕ)
    (x : cechH (modulesAb F).obj U n) :
    cechHLinearEquivH U hU hUaff A F n x = cechHAddEquivH U hU hUaff F n x := rfl
end GroundTheory.Arith.SchemeCoh
