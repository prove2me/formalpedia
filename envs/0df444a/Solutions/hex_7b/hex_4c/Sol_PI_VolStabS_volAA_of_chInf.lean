-- Prove2me | solution 1 for PI.VolStabS.volAA_of_chInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:59:25.694461+00:00
-- url     : https://prove2.me/submissions/b5000583-0c69-4c98-af62-761d5e8654a5

import Mathlib
import Definitions.hex_69.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVol
import Definitions.hex_7a.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVolS
import Definitions.hex_6a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSAInt
import Definitions.hex_fb.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVolTop
import Theorems.hex_a7.hex_19.Thm_PI_VolStabS_VolAAW_condAA_of
import Theorems.hex_f8.hex_d4.Thm_PI_VolStabS_VolAAW_condExact_of
import Theorems.hex_93.hex_fc.Thm_PI_VolStabS_sAf_holds
import Theorems.hex_03.hex_dd.Thm_PI_VolStabS_volAA_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabS
open VolAAW
namespace PI.VolStabS
theorem _root_.solution (hC : ChInf) : VolAA :=
  volAA_of (condAA_of (condExact_of sAf_holds hC))
end PI.VolStabS
