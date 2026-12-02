-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.H_twist_free_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:58:11.965567+00:00
-- url     : https://prove2.me/submissions/5da7d7f0-77d2-4b49-acc4-6d0f8fb3da80

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Theorems.hex_cc.hex_2f.Thm_GroundTheory_Arith_SchemeCoh_H_linearMap_comp
import Theorems.hex_4a.hex_6b.Thm_GroundTheory_Arith_SchemeCoh_H_linearMap_id
import Theorems.hex_6e.hex_47.Thm_GroundTheory_Arith_SchemeCoh_H_linearMap_sum
import Theorems.hex_06.hex_f5.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_twist_total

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
theorem _root_.solution {I : Type u} [Fintype I] [DecidableEq I] (k : ℤ) (p : ℕ)
    (x : Sheaf.H.{w'} (modulesAb ((twistEquiv (A := A) (n := n) k).functor.obj (freeP A n I))) p) :
    x = ∑ i, H.linearMap A ((twistEquiv k).functor.map (ιP i)) p
      (H.linearMap A ((twistEquiv k).functor.map (πP i)) p x) := by
  conv_lhs => rw [← LinearMap.id_apply (R := A) x, ← H.linearMap_id, ← twist_total k]
  rw [H.linearMap_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [H.linearMap_comp, LinearMap.comp_apply]
end GroundTheory.Arith.SchemeCoh.ProjSpace
