-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_yc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:48.827531+00:00
-- url     : https://prove2.me/submissions/fec35083-fdeb-4884-9f89-f3fc11d41e6c

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_d6.hex_34.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_X_le_perp
import Theorems.hex_4d.hex_5f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_mem_X
import Theorems.hex_cf.hex_7b.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_mem_span
import Theorems.hex_f3.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_of_span
import Theorems.hex_a1.hex_ac.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_of_perp
import Theorems.hex_c6.hex_31.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_iotaL_perp
import Theorems.hex_b2.hex_ba.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_apply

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
theorem _root_.solution (v : (VS D).V) : ycL F0 f' (gL σ hf hf' v) = ycL F0 f' v := by
  rw [gL_apply, map_add, map_add, yc_of_perp (X_le_perp F0 (xc_mem_X _)), yc_of_perp (iotaL_perp hf' _),
    yc_of_span hf' (yc_mem_span _), zero_add, zero_add]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
