-- Prove2me | solution 1 for PI.HookSteps.Cap.capelli_determinant_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:46:12.459289+00:00
-- url     : https://prove2.me/submissions/49f24c44-3d68-4d72-b515-b2deb1b89c9d

import Definitions.hex_4b.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliMain
import Definitions.hex_c0.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliOps
import Theorems.hex_04.hex_e9.Thm_PI_HookSteps_Cap_capelli_relation
import Theorems.hex_54.hex_ad.Thm_PI_HookSteps_Cap_capelli_left_holds
import Theorems.hex_91.hex_98.Thm_PI_HookSteps_Cap_capelli_square
import Theorems.hex_c5.hex_cc.Thm_PI_HookSteps_Cap_capelli_absolute_value
import Theorems.hex_15.hex_87.Thm_PI_HookSteps_Cap_detDetId_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.HookSteps PI.HookSteps.Cap
open MvPolynomial Finset
namespace PI.HookSteps.Cap
theorem _root_.solution : PI.HookSteps.DetDetId :=
  detDetId_of capelli_absolute_value capelli_square capelli_left_holds capelli_relation
end PI.HookSteps.Cap
