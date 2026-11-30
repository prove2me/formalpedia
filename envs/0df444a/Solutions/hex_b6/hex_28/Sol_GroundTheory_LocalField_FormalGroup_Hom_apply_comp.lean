-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.Hom.apply_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:37:52.229139+00:00
-- url     : https://prove2.me/submissions/16cd7ada-9eb6-4c94-8644-02ac84d3db4a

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
namespace GroundTheory.LocalField.FormalGroup.Hom
theorem _root_.solution (g : Hom G H) (f : Hom F G) {σ : Type*} (x : F.Point σ) :
    (g.comp f).apply x = g.apply (f.apply x) :=
  (substPoint_substPoint _ _ _ x).symm
end GroundTheory.LocalField.FormalGroup.Hom
