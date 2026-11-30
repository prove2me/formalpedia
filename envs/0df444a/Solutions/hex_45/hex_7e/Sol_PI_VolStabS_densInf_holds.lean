-- Prove2me | solution 1 for PI.VolStabS.densInf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:58:05.749131+00:00
-- url     : https://prove2.me/submissions/97384cbb-d673-42ba-9280-92cb5eac83c7

import Mathlib
import Definitions.hex_92.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfTR
import Definitions.hex_5b.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfAll
import Theorems.hex_bb.hex_80.Thm_PI_VolStabS_tensR_holds
import Theorems.hex_32.hex_19.Thm_PI_VolStabS_densInf_of_tensR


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
open PI.AdicCompletionValuation
namespace PI.VolStabS
theorem _root_.solution : DensInf := densInf_of_tensR tensR_holds
end PI.VolStabS
