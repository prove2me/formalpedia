-- Prove2me | solution 1 for GroundTheory.GroupCoh.augSES_tensorRight_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T05:55:32.4068+00:00
-- url     : https://prove2.me/submissions/2b9fd1d6-2c6e-44f3-9b50-151a75ce8356

import Mathlib
import Definitions.hex_74.hex_a5.Def_GroundTheory_TateCohomology_InducedNorm
import Definitions.hex_3b.hex_98.Def_GroundTheory_TateCohomology_DimensionShift
import Definitions.hex_ab.hex_b8.Def_GroundTheory_TateCohomology_TateConnecting
import Definitions.hex_44.hex_56.Def_GroundTheory_TateCohomology_AugmentationSES
import Theorems.hex_ae.hex_51.Thm_GroundTheory_GroupCoh_whiskerRight_retract
import Theorems.hex_03.hex_28.Thm_GroundTheory_GroupCoh_shortExact_map_tensorRight
import Theorems.hex_45.hex_0b.Thm_GroundTheory_GroupCoh_augSES_f_retract
import Theorems.hex_67.hex_05.Thm_GroundTheory_GroupCoh_augSES_shortExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable (k G)
variable {k G}
variable (k G)
variable {k G}
namespace GroundTheory.GroupCoh
theorem _root_.solution (A B : Rep.{u} k G) :
    (((augSES k G).obj A).map (tensorRight B)).ShortExact :=
  shortExact_map_tensorRight (augSES_shortExact A) B
    (Function.LeftInverse.injective (whiskerRight_retract _ _ (augSES_f_retract A) B))
end GroundTheory.GroupCoh
