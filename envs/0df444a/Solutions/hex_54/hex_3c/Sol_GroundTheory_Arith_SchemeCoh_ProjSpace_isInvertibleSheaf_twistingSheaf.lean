-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.isInvertibleSheaf_twistingSheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:10:08.235911+00:00
-- url     : https://prove2.me/submissions/62eca7e6-db8a-49b1-9dc7-afcb671825fd

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MvPolynomial
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
open ProjTwist
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (k : ℤ) :
    IsInvertibleSheaf (twistingSheaf (grading A n) k) := by
  intro x
  obtain ⟨j, hj⟩ := exists_mem_stdOpen_proj x
  exact ⟨stdOpen A n j, hj, upow (grading A n) (X_mem j) k, isBasisOn_upow _ (X_mem j) k⟩
end GroundTheory.Arith.SchemeCoh.ProjSpace
