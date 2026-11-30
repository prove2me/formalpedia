-- Prove2me | solution 1 for PI.VolStabW.volAA_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:40:38.652366+00:00
-- url     : https://prove2.me/submissions/669748d9-3e97-404c-b820-01247ec09f73

import Mathlib
import Definitions.hex_48.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensVol
import Definitions.hex_ea.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensVolS
import Definitions.hex_28.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensSAInt
import Definitions.hex_06.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensVolTop
import Theorems.hex_ba.hex_d6.Thm_PI_VolStabW_volAA_of_chInf
import Theorems.hex_b4.hex_2b.Thm_PI_VolStabW_chInf_of_lift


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
theorem _root_.solution (hL : ChLift) : VolAA :=
  volAA_of_chInf (chInf_of_lift hL)
end PI.VolStabW
