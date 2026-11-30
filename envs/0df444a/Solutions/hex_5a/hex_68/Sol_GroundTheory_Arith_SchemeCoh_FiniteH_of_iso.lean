-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.FiniteH.of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:04:01.116031+00:00
-- url     : https://prove2.me/submissions/99b00a5f-11dc-4eef-8596-a8787c968a1c

import Mathlib
import Definitions.hex_b3.hex_fe.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ExistsGeneratingSectionsTwist
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits Abelian
universe w' u
noncomputable section
variable {X : Scheme.{u}} [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
variable {A}
namespace GroundTheory.Arith.SchemeCoh
namespace FiniteH
theorem _root_.solution {F G : X.Modules} (e : F ≅ G) (hF : FiniteH.{w'} A F) :
    FiniteH.{w'} A G := fun p =>
  have := hF p
  Module.Finite.equiv (H.linearEquivOfIso.{w'} A e p)
end FiniteH
end GroundTheory.Arith.SchemeCoh
