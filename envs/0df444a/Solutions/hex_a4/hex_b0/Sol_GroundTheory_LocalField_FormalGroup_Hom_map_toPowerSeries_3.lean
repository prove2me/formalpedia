-- Prove2me | solution 3 for GroundTheory.LocalField.FormalGroup.Hom.map_toPowerSeries
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:55:05.204156+00:00
-- url     : https://prove2.me/submissions/3ec7d0b1-0d8c-434f-a14d-723479aa416f

import Mathlib
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries IsLocalRing
open GroundTheory.LocalField.FormalGroup.Hom
variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {F G : FormalGroup R}
theorem solution (h : Hom F G) :
    (h.map φ).toPowerSeries = PowerSeries.map φ h.toPowerSeries := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold h.map; try unfold toPowerSeries; try unfold PowerSeries.map; first | rfl | ring | abel | norm_num | simp_all | grind)
