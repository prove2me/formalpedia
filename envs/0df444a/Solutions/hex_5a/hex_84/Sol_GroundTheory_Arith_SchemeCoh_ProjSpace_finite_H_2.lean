-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.ProjSpace.finite_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:04:49.549667+00:00
-- url     : https://prove2.me/submissions/5bda9007-2cbb-4143-a1a3-7c9639eeb985

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Definitions.hex_3f.hex_43.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerreP
import Theorems.hex_54.hex_2f.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_serre_all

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
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (G : (projectiveSpace A n).Modules) (hG : IsCoherent G) (p : ℕ) :
    Module.Finite A (Sheaf.H.{w'} (modulesAb G) p) :=
  (serre_all (n + 1) p (by omega) G hG).1
end GroundTheory.Arith.SchemeCoh.ProjSpace
