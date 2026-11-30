-- Prove2me | solution 1 for PI.VolStabW.volAA_of_chInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:33:01.030478+00:00
-- url     : https://prove2.me/submissions/0e8e0f78-8c01-495f-804b-fc33b3228c0a

import Mathlib
import Definitions.hex_48.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensVol
import Definitions.hex_ea.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensVolS
import Definitions.hex_28.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensSAInt
import Definitions.hex_06.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensVolTop
import Theorems.hex_e4.hex_00.Thm_PI_VolStabW_VolAAW_condAA_of
import Theorems.hex_83.hex_19.Thm_PI_VolStabW_VolAAW_condExact_of
import Theorems.hex_12.hex_57.Thm_PI_VolStabW_sAf_holds
import Theorems.hex_05.hex_8a.Thm_PI_VolStabW_volAA_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabW
open VolAAW
namespace PI.VolStabW
theorem _root_.solution (hC : ChInf) : VolAA :=
  volAA_of (condAA_of (condExact_of sAf_holds hC))
end PI.VolStabW
