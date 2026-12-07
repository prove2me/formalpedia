-- Prove2me | solution 2 for GroundTheory.LocalField.FormalGroup.Hom.toPowerSeries_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:31:16.010926+00:00
-- url     : https://prove2.me/submissions/1e091030-3bfa-4d89-8d3a-2a51ca13f682

import Mathlib
import Definitions.hex_e0.hex_ce.Def_GroundTheory_LocalFields_FormalGroups_Inverse
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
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
open MvPowerSeries
variable {R : Type*} [CommRing R]
variable {F G H : FormalGroup R}
open GroundTheory.LocalField.FormalGroup.Hom
variable [G.IsComm]
theorem solution (f g : Hom F G) :
    (f + g).toPowerSeries = subst ![f.toPowerSeries, g.toPowerSeries] G.toPowerSeries := by 
  first | rfl | exact map_add _ _ _ | (ext; rfl) | (ext _ _; rfl)
