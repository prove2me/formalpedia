-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.Hom.exists_iso_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:37:54.884406+00:00
-- url     : https://prove2.me/submissions/ce28103a-3e91-4cc1-b37b-4e1b0fa8b454

import Mathlib
import Definitions.hex_e0.hex_ce.Def_GroundTheory_LocalFields_FormalGroups_Inverse
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Theorems.hex_dc.hex_eb.Thm_GroundTheory_LocalField_FormalGroup_Iso_isUnit_coeff_one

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
namespace GroundTheory.LocalField.FormalGroup
namespace Hom
theorem _root_.solution (f : Hom F G) :
    (∃ e : Iso F G, e.hom = f) ↔ IsUnit (PowerSeries.coeff 1 f.toPowerSeries) :=
  ⟨fun ⟨e, he⟩ => he ▸ e.isUnit_coeff_one, fun hf => ⟨Iso.ofIsUnit f hf, rfl⟩⟩
end Hom
end GroundTheory.LocalField.FormalGroup
