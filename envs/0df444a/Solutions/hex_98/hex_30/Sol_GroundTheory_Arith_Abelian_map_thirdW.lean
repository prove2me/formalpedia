-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_thirdW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:29:08.601148+00:00
-- url     : https://prove2.me/submissions/11e2d58e-f96a-4850-9214-3a62f198da22

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_7f.hex_2b.Thm_GroundTheory_Arith_Abelian_map_addSlope
import Theorems.hex_58.hex_8a.Thm_GroundTheory_Arith_Abelian_map_addIntercept
import Theorems.hex_a1.hex_80.Thm_GroundTheory_Arith_Abelian_map_thirdZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {S : Type*} [CommRing S] (f : R →+* S)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution : MvPowerSeries.map f (thirdW W) = thirdW (W.map f) := by
  rw [thirdW, map_add, map_mul, map_addSlope, map_thirdZ, map_addIntercept, thirdW]
end GroundTheory.Arith.Abelian
