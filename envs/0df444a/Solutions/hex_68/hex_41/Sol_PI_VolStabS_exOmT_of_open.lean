-- Prove2me | solution 1 for PI.VolStabS.exOmT_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:36.997969+00:00
-- url     : https://prove2.me/submissions/ce7a2cef-fbb8-420f-ab6f-72f4970fab0c

import Mathlib
import Definitions.hex_08.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocExOf
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_0d.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibFour
import Definitions.hex_d6.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibInf
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_35.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExOmTOfSteps
import Theorems.hex_1f.hex_64.Thm_P2M_PI_VolStabS_exOmT_of_steps__2589a80086e1
import Theorems.hex_9a.hex_f6.Thm_PI_VolStabS_densFibInf_holds
import Theorems.hex_15.hex_74.Thm_PI_VolStabS_densFibV_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
namespace PI.VolStabS
theorem _root_.solution (hI : FibInfEx) (hV : FibVEx) (hU : SdUniq) (hR : RestrProd) : ExOmT :=
  exOmT_of_steps' hI hV hU densFibInf_holds densFibV_holds hR
end PI.VolStabS
