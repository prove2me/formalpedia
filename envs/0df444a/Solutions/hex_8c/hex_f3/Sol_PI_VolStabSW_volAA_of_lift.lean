-- Prove2me | solution 1 for PI.VolStabSW.volAA_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:41:02.349171+00:00
-- url     : https://prove2.me/submissions/ef464bf0-d710-494e-ae7e-12e573f4f2c9

import Mathlib
import Definitions.hex_99.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVol
import Definitions.hex_46.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVolS
import Definitions.hex_03.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensSAInt
import Definitions.hex_54.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVolTop
import Theorems.hex_2f.hex_a1.Thm_PI_VolStabSW_volAA_of_chInf
import Theorems.hex_86.hex_dc.Thm_PI_VolStabSW_chInf_of_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabSW
open VolAAW
namespace PI.VolStabSW
theorem _root_.solution (hL : ChLift) : VolAA :=
  volAA_of_chInf (chInf_of_lift hL)
end PI.VolStabSW
