-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.iotaL_of_perpf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:33:22.706653+00:00
-- url     : https://prove2.me/submissions/533a31c1-4e10-4c93-ab6a-9f1e6d6f6c03

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_1f.hex_b1.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_of_perpf
import Theorems.hex_2b.hex_0c.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_iotaL_mk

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
variable {f f' : Fin D.R.rS → (VS D).V}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (hf' : IsDualF F0 f') (w : perpS (VS D) F0.X) (hw : ∀ a, (VS D).hT (f' a) w.1 = 0) :
    iotaL hf' (Submodule.Quotient.mk w) = w.1 := by
  rw [iotaL_mk, xc_of_perpf hw, sub_zero]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
