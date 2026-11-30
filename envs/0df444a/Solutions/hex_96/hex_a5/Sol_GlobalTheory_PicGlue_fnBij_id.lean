-- Prove2me | solution 1 for GlobalTheory.PicGlue.fnBij_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:15:05.220716+00:00
-- url     : https://prove2.me/submissions/f380bb28-a03a-47fe-a3ce-f66aad2e45fb

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PicGlue
variable {X Y : Scheme.{0}}
namespace GlobalTheory.PicGlue
theorem _root_.solution : FnBij (𝟙 X) := fun _ ↦ Function.bijective_id
end GlobalTheory.PicGlue
