-- Prove2me | solution 1 for PI.NGStepBBW.local_orbit_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:26:36.277209+00:00
-- url     : https://prove2.me/submissions/b457d430-e481-4f67-8a3e-056b0338e2a8

import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
import Theorems.hex_34.hex_9f.Thm_PI_NGStepBBW_isOpen_locO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel MeasureTheory
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
namespace PI.NGStepBBW
theorem _root_.solution : LocOOpen := fun _ _ _ _ _ _ _ _ _ L => isOpen_locO L
end PI.NGStepBBW
