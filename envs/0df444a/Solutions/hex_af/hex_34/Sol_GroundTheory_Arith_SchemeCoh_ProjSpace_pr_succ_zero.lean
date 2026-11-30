-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:36:35.501647+00:00
-- url     : https://prove2.me/submissions/c9e692bb-97fc-40a0-98d6-b27c5d1d4c0f

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct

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
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A : Type u) [CommRing A]
variable {A}
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (k : ℕ) (n : Fin (k + 2) → ℕ) :
    pr A (k + 1) n 0 = pullback.fst (toSpecBase A (n 0)) (mpStr A k (Fin.tail n)) := rfl
end GroundTheory.Arith.SchemeCoh.ProjSpace
