-- Prove2me | solution 1 for PI.VolStabSW.unfold_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:43:08.807273+00:00
-- url     : https://prove2.me/submissions/e600b479-0aaa-4475-9ee4-1dc7f44fbe1f

import Mathlib
import Definitions.hex_b4.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnfoldMain
import Definitions.hex_f3.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_HformSmulRight
import Definitions.hex_70.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FinTheta
import Definitions.hex_84.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnimodStab
import Definitions.hex_eb.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoMeas
import Definitions.hex_59.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoClose
import Definitions.hex_a8.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnfoldFin
import Theorems.hex_fe.hex_5b.Thm_PI_VolStabSW_finTheta_holds
import Theorems.hex_46.hex_be.Thm_PI_VolStabSW_invInv_holds
import Theorems.hex_b1.hex_67.Thm_PI_VolStabSW_measGrp_holds
import Theorems.hex_c0.hex_32.Thm_PI_VolStabSW_measOrb_holds
import Theorems.hex_ea.hex_b2.Thm_PI_VolStabSW_unfold_of
import Theorems.hex_29.hex_fe.Thm_PI_VolStabSW_witt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabSW
namespace PI.VolStabSW
theorem _root_.solution : Unfold :=
  unfold_of witt_holds finTheta_holds invInv_holds measOrb_holds measGrp_holds
end PI.VolStabSW
