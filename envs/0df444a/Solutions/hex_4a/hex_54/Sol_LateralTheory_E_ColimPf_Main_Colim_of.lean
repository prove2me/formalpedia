-- Prove2me | solution 1 for LateralTheory.E.ColimPf.Main.Colim_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:05:00.598381+00:00
-- url     : https://prove2.me/submissions/bea13058-b764-44cc-8340-e16d0e8cae25

import Definitions.hex_6b.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits_EtaleLiftToStrictLocalRingUniqueOnResidueField
import Definitions.hex_22.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits_ColimOf
import Theorems.hex_84.hex_10.Thm_LateralTheory_E_ColimPf_Colim_of
import Theorems.hex_3d.hex_b3.Thm_LateralTheory_E_ColimPf_RigidPf_etale_lift_to_strict_local_ring_unique_on_residue_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.ColimPf LateralTheory.E.ColimPf.Main
namespace LateralTheory.E.ColimPf.Main
theorem _root_.solution (hA : LateralTheory.E.ColimPf.Absorb) (hD : LateralTheory.E.ColimPf.Descend) : LateralTheory.E.SHLocPf.Colim :=
  LateralTheory.E.ColimPf.Colim_of hA LateralTheory.E.ColimPf.RigidPf.etale_lift_to_strict_local_ring_unique_on_residue_field hD
end LateralTheory.E.ColimPf.Main
