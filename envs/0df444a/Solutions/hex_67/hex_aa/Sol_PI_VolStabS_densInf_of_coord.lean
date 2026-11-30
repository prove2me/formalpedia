-- Prove2me | solution 1 for PI.VolStabS.densInf_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:14:59.512475+00:00
-- url     : https://prove2.me/submissions/354c046e-7f78-4ac0-963e-f4b3db2eacaa

import Mathlib
import Definitions.hex_c2.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfCV
import Definitions.hex_7e.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfTop
import Theorems.hex_6d.hex_b9.Thm_PI_VolStabS_submDens_holds
import Theorems.hex_e4.hex_d1.Thm_PI_VolStabS_densInf_of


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
namespace PI.VolStabS
theorem _root_.solution (h : CoordInf) : DensInf := densInf_of submDens_holds h
end PI.VolStabS
