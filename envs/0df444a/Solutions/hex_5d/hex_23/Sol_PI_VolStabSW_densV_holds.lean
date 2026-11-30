-- Prove2me | solution 1 for PI.VolStabSW.densV_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:25:43.587563+00:00
-- url     : https://prove2.me/submissions/dbb13eab-c14d-42ec-a958-1428ac2bd743

import Mathlib
import Definitions.hex_86.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVTop
import Definitions.hex_c7.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVDx
import Definitions.hex_9e.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVSec
import Definitions.hex_36.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExistsUnifFv
import Definitions.hex_d3.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVAll
import Theorems.hex_ed.hex_2e.Thm_PI_VolStabSW_densV_of_gram
import Theorems.hex_a8.hex_b6.Thm_PI_VolStabSW_dxOpen_of
import Theorems.hex_21.hex_37.Thm_PI_VolStabSW_gramFilt_of
import Theorems.hex_fd.hex_1a.Thm_PI_VolStabSW_secGram_holds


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
theorem _root_.solution : DensV :=
  densV_of_gram (gramFilt_of (dxOpen_of secGram_holds))
end PI.VolStabSW
