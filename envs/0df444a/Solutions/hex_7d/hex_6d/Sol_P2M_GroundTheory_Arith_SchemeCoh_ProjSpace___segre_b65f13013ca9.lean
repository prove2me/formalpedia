-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_ProjSpace___segre_b65f13013ca9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:51:55.215621+00:00
-- url     : https://prove2.me/submissions/14204a88-34ef-4c0f-a626-e88d1bb145bc

import Mathlib
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_b9.hex_e0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SegreGlue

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
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A : Type u) [CommRing A] (n m : ℕ)
variable {n m}
variable {A}
variable (A)
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (i : Fin (n + 1)) (j : Fin (m + 1)) :
    (segreOpen A i j).ι ≫ segre A n m = segreLocal A i j :=
  (segreCover A n m).ι_glueMorphisms _ _ (i, j)
end GroundTheory.Arith.SchemeCoh.ProjSpace
