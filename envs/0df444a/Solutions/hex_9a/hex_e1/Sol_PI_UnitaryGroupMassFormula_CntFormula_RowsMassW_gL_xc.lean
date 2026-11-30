-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_xc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:45:33.623105+00:00
-- url     : https://prove2.me/submissions/af70d627-2871-457a-9d86-610c00253412

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_4d.hex_5f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_mem_X
import Theorems.hex_1f.hex_b1.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_of_perpf
import Theorems.hex_53.hex_2e.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_iotaL_f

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
variable (σ : WbQ D F0 →ₗ[D.host.E] WbQ D F0) (hf : IsDualF F0 f) (hf' : IsDualF F0 f')
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (v : (VS D).V) :
    xcL F0 f' (xcL F0 f (v - ycL F0 f v) + iotaL hf' (σ (pL hf v))) = xcL F0 f (v - ycL F0 f v) := by
  rw [map_add, xc_of_X hf' (xc_mem_X _), xc_of_perpf (iotaL_f hf' _), add_zero]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
