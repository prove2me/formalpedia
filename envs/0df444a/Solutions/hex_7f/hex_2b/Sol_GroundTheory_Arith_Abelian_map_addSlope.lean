-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_addSlope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:57:32.622929+00:00
-- url     : https://prove2.me/submissions/2128022b-d1db-498a-88e3-e00ce75c4db4

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_99.hex_43.Thm_GroundTheory_Arith_Abelian_map_formalW
import Theorems.hex_61.hex_d8.Thm_GroundTheory_Arith_Abelian_map_divDiff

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
theorem _root_.solution : MvPowerSeries.map f (addSlope W) = addSlope (W.map f) := by
  rw [addSlope, map_divDiff, map_formalW, addSlope]
end GroundTheory.Arith.Abelian
