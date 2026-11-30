-- Prove2me | solution 1 for PI.VolStabS.densV_of_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:03:56.994912+00:00
-- url     : https://prove2.me/submissions/afdba4fd-bbaa-45d5-944a-a6422d85fd42

import Mathlib
import Definitions.hex_a6.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVCore
import Definitions.hex_ec.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_HenselCountHolds
import Definitions.hex_71.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_MeasureEqOfCos
import Definitions.hex_3f.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensAll
import Definitions.hex_88.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVTop
import Theorems.hex_33.hex_41.Thm_PI_VolStabS_cosDens_holds
import Theorems.hex_2d.hex_70.Thm_PI_VolStabS_densV_of_filt
import Theorems.hex_2b.hex_c7.Thm_PI_VolStabS_henselCount_holds
import Theorems.hex_4f.hex_73.Thm_PI_VolStabS_tensAll_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabS
namespace PI.VolStabS
theorem _root_.solution (hF : GramFilt) : DensV :=
  densV_of_filt henselCount_holds cosDens_holds tensAll_holds hF
end PI.VolStabS
