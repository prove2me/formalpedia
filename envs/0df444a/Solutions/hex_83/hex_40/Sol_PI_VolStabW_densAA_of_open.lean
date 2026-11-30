-- Prove2me | solution 1 for PI.VolStabW.densAA_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T12:36:31.476372+00:00
-- url     : https://prove2.me/submissions/3ed42f1b-ddcf-442c-9511-beb3397c5122

import Mathlib
import Definitions.hex_0a.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensHIL
import Definitions.hex_cb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensHF
import Definitions.hex_6e.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensFFAll
import Definitions.hex_eb.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensHH
import Definitions.hex_48.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensVol
import Definitions.hex_b2.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensHTop
import Theorems.hex_ff.hex_93.Thm_PI_VolStabW_densAA_of
import Theorems.hex_9a.hex_28.Thm_PI_VolStabW_fFCount_holds
import Theorems.hex_ac.hex_b4.Thm_PI_VolStabW_fibLat_holds
import Theorems.hex_ec.hex_9d.Thm_PI_VolStabW_idxAA_of
import Theorems.hex_4d.hex_06.Thm_PI_VolStabW_idxL_holds
import Theorems.hex_69.hex_0a.Thm_PI_VolStabW_latFacts_holds
import Theorems.hex_23.hex_8e.Thm_PI_VolStabW_resAA_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabW
namespace PI.VolStabW
theorem _root_.solution (hV : VolAA) (hH : HensAA) (hI : IdxH) (hC : CntAA) : DensAA :=
  densAA_of fibLat_holds fFCount_holds
    (resAA_of hV latFacts_holds hH (idxAA_of idxL_holds hI) hC)
end PI.VolStabW
