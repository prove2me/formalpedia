-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.Hom.one_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:24:55.822405+00:00
-- url     : https://prove2.me/submissions/3549f310-f8e9-4479-a7f1-4821513d4229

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
variable [F.IsComm]
namespace GroundTheory.LocalField.FormalGroup.Hom
theorem _root_.solution {σ : Type*} (x : F.Point σ) : (1 : Hom F F).apply x = x :=
  substPoint_X x _
end GroundTheory.LocalField.FormalGroup.Hom
