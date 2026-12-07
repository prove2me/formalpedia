-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.map_divDiff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:32:41.673481+00:00
-- url     : https://prove2.me/submissions/290160d3-5bc3-496a-9f6e-7c34b4aab60b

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
