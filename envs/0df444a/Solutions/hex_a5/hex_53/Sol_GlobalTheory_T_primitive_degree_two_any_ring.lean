-- Prove2me | solution 1 for GlobalTheory.T.primitive_degree_two_any_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:05:08.818504+00:00
-- url     : https://prove2.me/submissions/8418a119-d7ac-4fbb-9d15-2b2e056e6889

import Mathlib
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveDegreeTwoAnyRing
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_1f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveDegreeTwoAnyRingStatement
import Theorems.hex_fb.hex_59.Thm_GlobalTheory_Obs_primE2_any_ring


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PrimitiveExtendedDegTwoVanish := by
  first | exact @GlobalTheory.Obs.primE2_any_ring | exact GlobalTheory.Obs.primE2_any_ring | (intros; apply GlobalTheory.Obs.primE2_any_ring <;> assumption)
end _root_.GlobalTheory.T
