-- Prove2me | solution 1 for PI.IwaMeasEx.PD.Bm_Bi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:15:28.295526+00:00
-- url     : https://prove2.me/submissions/c672ba6e-d8cc-4875-b584-95fc1fa52fa8

import Definitions.hex_ea.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MemLeviGLOf
import Definitions.hex_c8.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AntiLevWittJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.PD
open Matrix NumberField Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs Formalism.L2.S.S7.WittLeviSubgroups
open scoped TensorProduct
variable {I : AutInst} {J : ℕ} (Fr : WittFrame I J)
namespace PI.IwaMeasEx.PD
theorem _root_.solution : Bm Fr * Bi Fr = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
end PI.IwaMeasEx.PD
