-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.cechHLinearEquivH_apply
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T04:24:27.276154+00:00
-- url     : https://prove2.me/submissions/62a02f8b-964b-4f80-9ae0-5f1f0f181a59

import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Mathlib
import Mathlib.Tactic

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
theorem _root_.solution (F : X.Modules) [F.IsQuasicoherent] (n : ℕ)
    (x : cechH (modulesAb F).obj U n) :
    cechHLinearEquivH U hU hUaff A F n x = cechHAddEquivH U hU hUaff F n x  := by
  intros
  rfl

