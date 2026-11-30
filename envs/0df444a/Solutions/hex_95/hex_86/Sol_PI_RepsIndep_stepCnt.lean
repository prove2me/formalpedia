-- Prove2me | solution 1 for PI.RepsIndep.stepCnt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:49:08.956395+00:00
-- url     : https://prove2.me/submissions/f6710d0a-92fe-4875-a7c8-4668e10d3da1

import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Definitions.hex_c8.hex_e5.Def_Formalism_PeriodIntegrals_RepsIndep
import Definitions.hex_58.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_FrameOKMap
import Theorems.hex_4a.hex_52.Thm_PI_RepsIndep_Tr_cntZ_map
import Theorems.hex_11.hex_19.Thm_PI_RepsIndep_Tr_lf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.UniformConstantsAndStatements
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.RepsIndep
theorem _root_.solution (D : D7) : StepCnt D := by
  unfold StepCnt
  intro T T' F0 Λ _ γ₀ hγ hfix Z
  have h := PI.RepsIndep.Tr.cntZ_map T' hγ.1 Λ (lf D F0) Z
  rwa [PI.RepsIndep.Tr.lf_map F0 hγ hfix] at h
end PI.RepsIndep
