-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.subsingleton_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:37:27.953861+00:00
-- url     : https://prove2.me/submissions/b5d91c6f-3293-4791-87ae-b14a26cd85bf

import Mathlib
import Definitions.hex_3f.hex_2e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjCechCompute
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Theorems.hex_f6.hex_97.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_nonempty_cechH_equiv_H
import Theorems.hex_ad.hex_90.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_cechH_of_gt
import Theorems.hex_1e.hex_f6.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_cechH_of_lt
import Theorems.hex_d8.hex_02.Thm_GroundTheory_Arith_SchemeCoh_nonempty_cechH_equiv_H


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
open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (k : ℤ) {q : ℕ} (hq0 : 0 < q) (hqn : q ≠ n) :
    Subsingleton (Sheaf.H.{w'} (modulesAb (twistingSheaf (grading A n) k)) q) := by
  obtain ⟨e⟩ := nonempty_cechH_equiv_H (A := A) (n := n) k q
  have : Subsingleton (cechH (twistAb A n k) (cover A n) q) := by
    rcases Nat.lt_or_gt_of_ne hqn with h | h
    · exact subsingleton_cechH_of_lt hq0 h
    · exact subsingleton_cechH_of_gt h
  exact e.symm.toEquiv.subsingleton
end GroundTheory.Arith.SchemeCoh.ProjSpace
