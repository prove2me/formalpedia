-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.subsingleton_H_twist_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:59:47.175488+00:00
-- url     : https://prove2.me/submissions/d4cd01df-3b46-4aeb-925b-9fcad106de40

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Theorems.hex_9d.hex_6b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_H_twist_free_eq
import Theorems.hex_e7.hex_81.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_H_twistingSheaf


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (I : Type u) [Finite I] {k : ℤ} (hk : 0 ≤ k) {p : ℕ}
    (hp : 0 < p) : Subsingleton (Sheaf.H.{w'}
      (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj (freeP A n I))) p) := by
  classical
  have := Fintype.ofFinite I
  have h1 : Subsingleton (Sheaf.H.{w'} (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj
      (𝟙_ (projectiveSpace A n).Modules))) p) :=
    have := subsingleton_H_twistingSheaf.{w'} (A := A) (n := n) hk hp
    (H_twistUnitEquiv (A := A) (n := n) k p).toEquiv.subsingleton
  refine ⟨fun x y => ?_⟩
  rw [H_twist_free_eq k p x, H_twist_free_eq k p y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Subsingleton.elim
    (H.linearMap A ((twistEquiv k).functor.map (πP i)) p x)
    (H.linearMap A ((twistEquiv k).functor.map (πP i)) p y)]
end GroundTheory.Arith.SchemeCoh.ProjSpace
