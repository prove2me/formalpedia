-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.map_divDiff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:52:33.676088+00:00
-- url     : https://prove2.me/submissions/4c48f5e6-70e7-42c3-9bb7-14d932a04cfb

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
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
theorem solution {S : Type*} [CommRing S] (φ : R →+* S) (f : PowerSeries R) :
    MvPowerSeries.map φ (divDiff f) = divDiff (PowerSeries.map φ f) := by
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
  | (try unfold MvPowerSeries.map; try unfold divDiff; try unfold PowerSeries.map; first | rfl | ring | abel | norm_num | simp_all | grind)
