-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hX_gL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:28:30.718976+00:00
-- url     : https://prove2.me/submissions/7ae7aa5a-92fc-4623-9182-2744460a8952

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_a7.hex_c7.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_X
import Theorems.hex_9c.hex_f3.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_perp
import Theorems.hex_4d.hex_5f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_mem_X
import Theorems.hex_23.hex_de.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_yc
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
theorem _root_.solution {x : (VS D).V} (hx : x ∈ F0.X) (w : (VS D).V) :
    (VS D).hT x (gL σ hf hf' w) = (VS D).hT x w := by
  rw [gL_apply, map_add, map_add, hX_X F0 hx (xc_mem_X _), hX_perp F0 hx (iotaL_perp hf' _), hX_yc hf' hx,
    zero_add, zero_add]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
