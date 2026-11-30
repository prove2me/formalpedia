-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_thirdZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:20:13.389354+00:00
-- url     : https://prove2.me/submissions/6a7e6975-1a47-41df-a4d1-f48c612fbd5b

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_2b.hex_4c.Thm_GroundTheory_Arith_Abelian_map_secantB
import Theorems.hex_5e.hex_f5.Thm_GroundTheory_Arith_Abelian_map_secantA
import Theorems.hex_80.hex_b8.Thm_GroundTheory_Arith_Abelian_map_invOfUnit_one
import Theorems.hex_db.hex_85.Thm_GroundTheory_Arith_Abelian_constantCoeff_secantB
import Theorems.hex_7f.hex_2b.Thm_GroundTheory_Arith_Abelian_map_addSlope
import Theorems.hex_58.hex_8a.Thm_GroundTheory_Arith_Abelian_map_addIntercept
import Theorems.hex_ef.hex_63.Thm_GroundTheory_Arith_Abelian_map_C_comp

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
theorem _root_.solution : MvPowerSeries.map f (thirdZ W) = thirdZ (W.map f) := by
  rw [thirdZ, map_sub, map_sub, map_neg, map_mul, MvPowerSeries.map_X, MvPowerSeries.map_X,
    map_invOfUnit_one f (constantCoeff_secantB W), map_secantA, map_secantB, map_C_comp,
    map_addSlope, map_addIntercept, thirdZ]
end GroundTheory.Arith.Abelian
