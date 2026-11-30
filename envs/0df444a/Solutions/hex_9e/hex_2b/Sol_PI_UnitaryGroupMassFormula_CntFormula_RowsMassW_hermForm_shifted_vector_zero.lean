-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hermForm_shifted_vector_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:28:32.952132+00:00
-- url     : https://prove2.me/submissions/5372f53a-95c7-4764-8989-74161fd5f53a

import Mathlib
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution {g : Fin D.R.rS → (VS D).V} {l0 : (VS D).V} (hl1 : (VS D).hT l0 F0.z = 1) (b : Fin D.R.rS) :
    (VS D).hT (gz (F0 := F0) g l0 b) F0.z = 0 := by
  rw [gz, map_sub, LinearMap.sub_apply, map_smulₛₗ, LinearMap.smul_apply, hl1, starRingEnd_apply, smul_eq_mul,
    mul_one, ← hT_swap D, sub_self]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
