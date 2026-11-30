-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.yc_gz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:26:30.690055+00:00
-- url     : https://prove2.me/submissions/b4cbab4e-e8e7-4295-9f66-3a551d28800a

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
theorem _root_.solution (g : Fin D.R.rS → (VS D).V) (l0 v : (VS D).V) :
    ycL F0 (gz (F0 := F0) g l0) v = ycL F0 g v - (VS D).hT F0.z (ycL F0 g v) • l0 := by
  rw [ycL_apply, ycL_apply, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [gz, smul_sub, map_smul, smul_eq_mul, smul_smul]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
