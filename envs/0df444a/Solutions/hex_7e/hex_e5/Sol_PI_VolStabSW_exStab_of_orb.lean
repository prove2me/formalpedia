-- Prove2me | solution 1 for PI.VolStabSW.exStab_of_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:04:10.108044+00:00
-- url     : https://prove2.me/submissions/fe8f27f0-0e50-4622-b8ed-bab09b85fa55

import Definitions.hex_91.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExStabU
import Definitions.hex_59.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoClose
import Definitions.hex_a1.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExStabFin
import Theorems.hex_98.hex_a6.Thm_PI_VolStabSW_exStab_of_U
import Theorems.hex_c6.hex_fb.Thm_PI_VolStabSW_lcscPolish_holds
import Theorems.hex_0a.hex_5c.Thm_PI_VolStabSW_secCtblW_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
namespace PI.VolStabSW
theorem _root_.solution (hO : OrbTup) (hI : NuInv) (hF : NuFin) (hN : NuNeZero) : ExStab :=
  exStab_of_U secCtblW_holds lcscPolish_holds hO hI hF hN
end PI.VolStabSW
