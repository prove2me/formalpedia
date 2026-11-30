-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.awayCongr_chartAlgebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:03:22.470519+00:00
-- url     : https://prove2.me/submissions/55e2eb07-00a7-4b0e-a244-360bc97bd409

import Mathlib
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_cb.hex_17.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjBaseChange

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
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ)
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution {s t : MvPolynomial (Fin (n + 1)) B} (h : s = t) (b : B) :
    awayCongr B n h (chartAlgebraMap B s b) = chartAlgebraMap B t b := by
  subst h
  rfl
end GroundTheory.Arith.SchemeCoh.ProjSpace
