-- Prove2me | solution 1 for P2M_GroundTheory_LocalField_FormalGroup_Hom_constantCoeff_eq_zero__3b2369d895ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:32:53.680025+00:00
-- url     : https://prove2.me/submissions/390ab24a-4232-4d5d-a481-d6a93f53a168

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
theorem _root_.solution (f : Hom F G) : constantCoeff f.toPowerSeries = 0 :=
  f.constantCoeff_eq_zero
end GroundTheory.LocalField.FormalGroup.Hom
