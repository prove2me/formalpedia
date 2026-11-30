-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.neg_le_ord_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:10:30.402372+00:00
-- url     : https://prove2.me/submissions/96ce6c04-8efc-421a-b207-8bb01ff6c8e0

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Definitions.hex_53.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso
import Theorems.hex_ee.hex_e2.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_valuation_le_exp_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (D : WeilDivisor X) {U : X.Opens} (m : divisorSections D U)
    (Z : PrimeDivisor X) (hZ : Z.point ∈ U) (hm : m.1 ⟨Z.point, hZ⟩ ≠ 0) :
    -D Z ≤ Z.ord (m.1 ⟨Z.point, hZ⟩) :=
  (Z.valuation_le_exp_iff hm (D Z)).mp (m.2.2 ⟨Z.point, hZ⟩ Z.2)
end GroundTheory.Arith.SchemeCoh
