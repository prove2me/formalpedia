-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_addIntercept
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:11:49.846269+00:00
-- url     : https://prove2.me/submissions/ebe7c990-ff57-4938-84b8-31a389b63502

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_b5.hex_16.Thm_GroundTheory_Arith_Abelian_map_wAt
import Theorems.hex_7f.hex_2b.Thm_GroundTheory_Arith_Abelian_map_addSlope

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
theorem _root_.solution : MvPowerSeries.map f (addIntercept W) = addIntercept (W.map f) := by
  rw [addIntercept, map_sub, map_mul, map_wAt W f (MvPowerSeries.constantCoeff_X _),
    MvPowerSeries.map_X, map_addSlope, addIntercept]
end GroundTheory.Arith.Abelian
